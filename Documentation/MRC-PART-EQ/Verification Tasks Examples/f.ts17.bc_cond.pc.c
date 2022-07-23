int basecase_reached = 0;

/*** global declarations side 0: ***/
float  rvs0_rv_mult(float  x, float  y);
float  rvs0_rv_div(float  x, float  y);
int  rvs0_rv_mod(int  x, int  y);
int  chk0_f(int  n);
int  rvs0_main();
void  __CPROVER_assume(_Bool  rv_arg_74);

/*** global declarations side 1: ***/
float  rvs1_rv_mult(float  x, float  y);
float  rvs1_rv_div(float  x, float  y);
int  rvs1_rv_mod(int  x, int  y);
int  chk1_f(int  n);
int  rvs1_main();
void  __CPROVER_assume(_Bool  rv_arg_75);

/*** end of global declarations side 1: ***/
/*** end of global declarations. ***/

/*** Functions side 0: ***/
int  chk0_f_deepest_empty(int  n)
{
  return 0;
}

int  og_chk0_f(int  n)
{
  if ((((n<=0)) || ((n>0) && (n<=2))))
    basecase_reached = 1;
  if (n <= 0)
  {
    return 0;
  }

  if (n <= 2)
  {
    return 1;
  }

  return chk0_f_deepest_empty(n - 1) + chk0_f_deepest_empty(n - 2);
}

int  chk0_f(int  n)
{
  
    og_chk0_f(n);
	if(!basecase_reached) pathcrawler_assume(1 == 0);
    return 0;
}


/*** Functions side 1: ***/
int  chk1_f_deepest_empty(int  n)
{
  return 0;
}

int  chk1_f_deepest_assume_false(int  n)
{
  pathcrawler_assume(0 == 1);
  return 0;
}

int  og_chk1_f(int  n)
{
  if ((((n>0) && (n<=2)) || ((n<=0))))
    basecase_reached = 1;
  if (n <= 0)
  {
    return 0;
  }

  if (n <= 2)
  {
    return 1;
  }

  int  parity_bit = n & 1;
  if (parity_bit)
  {
    return chk1_f_deepest_assume_false(n - 3) + chk1_f_deepest_assume_false(n - 2) + chk1_f_deepest_assume_false(n - 2);
  }

  return chk1_f_deepest_empty(n - 1) + chk1_f_deepest_empty(n - 2);
}

int  chk1_f(int  n)
{
  
	og_chk1_f(n);
	if(!basecase_reached) pathcrawler_assume(1 == 0);
  return 0;
}

