// Equal

int f(int n) {
    if (n < 1) return 0;
    if (n == 1 || n == 2) return 1;
    int results = 0;
    /*int f1 = f(n - 1);
    int f2 = f(n - 2);
    int f3 = f(n - 3);
    if (n % 2 == 0)
        results = f2 + f2 + f3;
    if (n % 2 == 1)
       results = f1 + f2;
    return results;*/
    return f(n - 2) + f(n - 2) + f(n - 3);

    

}
int main() {
    int n;
    return f(n);
}