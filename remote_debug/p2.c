// RVT succeeds in proving this equivalence with the CS_PART_EQ rule

int f(int n) {
    if (n <= 0) return 0;
    if (n <= 2) return 1;
    int parity_bit = n & 1;
    if (parity_bit)
        return f(n - 3) + f(n - 2) + f(n - 2);
    else
        return f(n - 1) + f(n - 2);
}

int main() {
    int n;
    return f(n);
}