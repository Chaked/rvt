import stainless.collection._

def sum(n: BigInt): BigInt = {
  if (n <= 1) n
  else if (n == 2) 3
  else if (n == 3) 6
  else n + n - 1 + n - 2 + sum(n-3)
}

def sum1(n: BigInt): BigInt = {
  if (n <= 1) n
  else if (n == 2) 3
  else if (n == 3) 6
  else if (n == 4) 10
  else if (n == 5) 15
  else n + n - 1 + n - 2 + n - 3 + n - 4 + sum1(n-5)
}

