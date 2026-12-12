long long multiply(long long *a, long long *b, long long *out) {
    long long i = 0;
    while (i < 2) {
        long long j = 0;
        while (j < 2) {
            long long k = 0;
            long long sum = 0;
            while (k < 2) {
                sum = sum + a[i * 2 + k] * b[k * 2 + j];
                k = k + 1;
            }
            out[i * 2 + j] = sum;
            j = j + 1;
        }
        i = i + 1;
    }
    return 0;
}

long long matrix(long long x) {
    long long a[4];
    long long b[4];
    long long out[4];
    a[0] = x;
    a[1] = -2;
    a[2] = 3;
    a[3] = 4;
    b[0] = 5;
    b[1] = 6;
    b[2] = 7;
    b[3] = 8;
    long long status = multiply(a, b, out);
    return status + out[0] + out[1] * 100 + out[2] * 10000 + out[3] * 1000000;
}
