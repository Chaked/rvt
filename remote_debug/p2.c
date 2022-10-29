
int f(int x) {
    int n;
    if (x <= 1) return x;
    n = x >> 1;
    if (x % 2)
        n = 6 * n + 4;
    return f(n);
}

int main() {
    int i, result;
    result = f(i);
}
/*int fact(int n) {
    if (n <= 0) return 1;
    return n * fact(n - 1);
}


int main() {
    int n;
    return fact(n);
}
///////////////////////////////////////////
int f(int n) {
    if (n <= 0) return 0;
    if (n == 1) return 1;
    return f(n - 1) + f(n - 2);
}

int main() {
    int n;
    return f(n);
}*/
