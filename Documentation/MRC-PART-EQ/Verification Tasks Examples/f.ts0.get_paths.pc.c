
/*** global declarations side 0: ***/
float  rvs0_rv_mult(float  x, float  y);
float  rvs0_rv_div(float  x, float  y);
int  rvs0_rv_mod(int  x, int  y);
int  chk0_f(int  n);
int  rvs0_main();
void  __CPROVER_assume(_Bool  rv_arg_6);

/*** global declarations side 1: ***/
float  rvs1_rv_mult(float  x, float  y);
float  rvs1_rv_div(float  x, float  y);
int  rvs1_rv_mod(int  x, int  y);
int  chk1_f(int  n);
int  rvs1_main();
void  __CPROVER_assume(_Bool  rv_arg_7);

/*** end of global declarations side 1: ***/
/*** end of global declarations. ***/

/*** Functions side 0: ***/
int  chk0_f_deepest_empty(int  n)
{
  return 0;
}

int  chk0_f(int  n)
{
  if (n <= 0)
  {
    return 0;
  }

  if (n == 1)
  {
    return 1;
  }

  return chk0_f_deepest_empty(n - 1) + chk0_f_deepest_empty(n - 2);
}

int  rvs0_main()
{
  int  n;

  return chk0_f(n);
}


/*** Functions side 1: ***/
int  chk1_f_deepest_empty(int  n)
{
  return 0;
}

int  chk1_f(int  n)
{
  if (n <= 0)
  {
    return 0;
  }

  if (n <= 2)
  {
    return 1;
  }

  return chk1_f_deepest_empty(n - 3) + chk1_f_deepest_empty(n - 2) + chk1_f_deepest_empty(n - 2);
}

int  rvs1_main()
{
  int  n;

  return chk1_f(n);
}

