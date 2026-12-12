long long binary_search(long long *a, long long size, long long key) {
    long long low = 0;
    long long high = size;
    while (low < high) {
        long long mid = low + (high - low) / 2;
        if (a[mid] == key) {
            break;
        }
        if (a[mid] < key) {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    if (low >= high) {
        return -1;
    }
    return low + (high - low) / 2;
}

long long search(long long key) {
    long long a[7];
    a[0] = -9;
    a[1] = -2;
    a[2] = 0;
    a[3] = 3;
    a[4] = 11;
    a[5] = 35;
    a[6] = 72;
    long long result = binary_search(a, 7, key);
    return result;
}
