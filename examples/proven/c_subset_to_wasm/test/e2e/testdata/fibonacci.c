long long fib(long long n) {
    long long saved = n;
    long long *keep = &saved;
    if (n <= 1) {
        return *keep;
    }
    long long second = fib(n - 2);
    long long first = fib(*keep - 1);
    return first + second + (*keep - n);
}
