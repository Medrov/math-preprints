// Independent finite checks for the paper on Kurkov's prime-sorting conjecture.
// Build with c++ -O2 -std=c++17 check_finite.cpp -o check_finite
#include <algorithm>
#include <cstdint>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::int64_t;
constexpr int last_small = 1563;
constexpr int first_large = 1000000;
constexpr int last_time = 2400000;

void require(bool ok, const std::string& context, int index = 0) {
    if (!ok) throw std::runtime_error(context + " at " + std::to_string(index));
}

struct PrimeData {
    std::vector<bool> prime;
    std::vector<int> list{0};  // One-based prime indices.
    std::vector<int> count;
    std::vector<Integer> cost;

    PrimeData() : prime(8000001, true), count(last_time+1), cost(last_time+1) {
        prime[0] = prime[1] = false;
        int limit = static_cast<int>(prime.size()) - 1;
        for (int p = 2; p*p <= limit; ++p)
            if (prime[p])
                for (int j = p*p; j <= limit; j += p) prime[j] = false;
        for (int j = 1; j <= limit; ++j) {
            if (prime[j]) list.push_back(j);
            if (j <= last_time) {
                count[j] = count[j-1] + prime[j];
                cost[j] = cost[j-1] + (prime[j] ? j-1 : 0);
            }
        }
        require(static_cast<int>(list.size()) > first_large/2, "sieve coverage");
    }
};

Integer maximum(const PrimeData& data, int n) {
    Integer result = 0;
    for (int i = 1; i <= n; ++i)
        result = std::max(result, Integer(data.list[i]) * (n+1-i));
    return result;
}

int sorted_value(const PrimeData& data, int m) {
    std::vector<int> lengths(m);
    int needed = m;
    for (int t = m-1; t >= 2; --t) {
        lengths[t] = needed;
        if (needed > t) needed = ((needed+t-1)/t)*t;
    }
    std::vector<int> values(needed);
    for (int j = 0; j < needed; ++j) values[j] = j+1;
    for (int t = 2; t < m; ++t) {
        for (int j = t; j < static_cast<int>(values.size()); j += t) {
            auto begin = values.begin()+j;
            auto end = begin+t;
            if (data.prime[t]) std::sort(begin, end, std::greater<int>());
            else std::sort(begin, end);
        }
        values.resize(lengths[t]);
    }
    return values.at(m-1);
}

Integer reserve(int t, int q, int quota) {
    return Integer(std::max(0, q-quota)) * (t+1-q);
}

void check_small(const PrimeData& data) {
    for (int n = 2; n <= 13; ++n) {
        int value = sorted_value(data, data.list[n-1]+1);
        Integer expected = maximum(data, n);
        require(n == 5 ? (expected == 15 && value == 16) : value == expected,
                "direct sorting", n);
        for (int j = 1; j <= data.list[n-1]; ++j)
            require(sorted_value(data, j) < value, "strict record", n);
    }
    std::cout << "2..13: direct sorting and strict records; a(5)=15, b(8)=16\n";
    int last = data.list[last_small-1]-1;
    int width = last+3;
    std::vector<int> prev(width+1), next(width+1);
    std::vector<std::vector<int>> wide(2, std::vector<int>(last+1));
    for (int t = 1; t <= last; ++t) {
        const auto bound = [&](int k) -> int {
            return k <= width ? prev[k] : static_cast<int>(data.cost[t-1]);
        };
        for (int q = 1; q <= width; ++q) {
            int k = q+q/t, r = q%t;
            int left = bound(k), right = bound(k+1);
            int error;
            if (r == 0) error = left;
            else if (data.prime[t]) error = std::max({t-1, left+r, right+t-r});
            else error = std::max({0, left-r, right-(t-r)});
            next[q] = std::min(error, static_cast<int>(data.cost[t]));
        }
        for (int j = 0; j < 2; ++j) wide[j][t] = next[(t+j)/2+1];
        prev.swap(next);
    }
    for (int n = 14; n <= last_small; ++n) {
        Integer score = maximum(data, n);
        for (int t = 1; t < data.list[n-1]; ++t) {
            for (int j = 0; j < 2; ++j) {
                int q = (t+j)/2+1;
                Integer x = Integer(q)*(t+1);
                for (int d = 0; d <= 1; ++d) {
                    Integer B = score-d;
                    Integer a = std::min(B, x-reserve(t,q,n-d-data.count[t]));
                    if (wide[j][t] > B+x-2*a)
                        throw std::runtime_error("wide exit n=" + std::to_string(n) + ", t=" + std::to_string(t));
                }
            }
        }
    }
    std::cout << "14..1563: both cutoffs at every wide exit through t=" << last << '\n';
}

void check_middle(const PrimeData& data) {
    // At time t, every n up to safe satisfies both inequalities at a wide exit.
    std::vector<int> last_failure(first_large+1);
    for (int t = 3; t <= last_time; ++t) {
        Integer safe = first_large;
        for (int j = 0; j < 2; ++j) {
            int q = (t+j)/2+1, h = t+1-q;
            Integer needed = (data.cost[t]+h-1)/h;
            safe = std::min(safe, q + data.count[t] - needed);
        }
        if (safe < first_large-1) {
            int first_bad = static_cast<int>(std::max<Integer>(last_small+1, safe+1));
            last_failure[first_bad] = t;
        }
    }
    int cutoff = 3;
    for (int n = last_small+1; n < first_large; ++n) {
        cutoff = std::max(cutoff, last_failure[n]+1);
        require(cutoff <= last_time && data.count[cutoff] <= n-2, "cutoff position", n);
        int q = cutoff/2;
        Integer net = Integer(q)*(cutoff+1) - reserve(cutoff, q, n-data.count[cutoff]);
        Integer middle = Integer(data.list[n/2])*(n+1-n/2);
        require(net + data.cost[cutoff] < middle, "cutoff inequality", n);
        if (n == last_small+1 || n == first_large-1)
            std::cout << "n=" << n << ", T=" << cutoff << ", N+K=" << net+data.cost[cutoff]
                      << ", middle=" << middle << '\n';
    }
    std::cout << "1564..999999: cutoff and both wide exits covered\n";
}

int main() {
    try {
        PrimeData data;
        check_small(data);
        check_middle(data);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
