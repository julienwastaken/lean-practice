# Natural Number Game Solutions

## Tutorial World

### Level 1

```lean
rfl
```

### Level 2

```lean
rw [h]
rfl
```

### Level 3

```lean
rw [two_eq_succ_one]
rw [one_eq_succ_zero]
rfl
```

### Level 4

```lean
rw [← one_eq_succ_zero]
rw [← two_eq_succ_one]
rfl
```

### Level 5

```lean
rw [add_zero]
rw [add_zero]
rfl
```

### Level 6

```lean
rw [add_zero c]
rw [add_zero]
rfl
```

### Level 7

```lean
rw [one_eq_succ_zero]
rw [add_succ]
rw [add_zero]
rfl
```

### Level 8

```lean
rw [two_eq_succ_one]
rw [four_eq_succ_three]
rw [← two_eq_succ_one]
rw [two_eq_succ_one]
rw [add_succ]
rw [one_eq_succ_zero]
rw [add_succ]
rw [add_zero]
rw [succ_eq_add_one]
rw [succ_eq_add_one]
rw [succ_eq_add_one]
rw [succ_eq_add_one]
rw [one_eq_succ_zero]
rw [add_succ]
rw [add_succ]
rw [add_succ]
rw [add_succ]
rw [add_zero]
rw [add_zero]
rw [add_zero]
rw [add_zero]
rw [← one_eq_succ_zero]
rw [← two_eq_succ_one]
rw [← three_eq_succ_two]
rfl
```

---

## Addition World

### Level 1

```lean
induction n with d hd
rw [add_zero]
rfl
rw [add_succ]
rw [hd]
rfl
```

### Level 2

```lean
induction b with b hb
rw [add_zero]
rw [add_zero]
rfl
rw [add_succ]
rw [hb]
rw [add_succ]
rfl
```

### Level 3

```lean
induction b with d hd
rw [add_zero]
rw [zero_add]
rfl
rw [add_succ]
rw [hd]
rw [succ_add]
rfl
```

### Level 4

```lean
induction c with d hd
rw [add_zero]
rw [add_zero]
rfl
rw [add_succ]
rw [add_succ]
rw [add_succ]
rw [hd]
rfl
```

### Level 5

```lean
rw [add_assoc]
rw [add_comm b]
rw [← add_assoc]
rfl
```

---

## Multiplication World

### Level 1

```lean
rw [one_eq_succ_zero]
rw [mul_succ]
rw [mul_zero]
rw [zero_add]
rfl
```

### Level 2

```lean
induction m with d hd
rw [mul_zero]
rfl
rw [mul_succ]
rw [hd]
rw [add_zero]
rfl
```

### Level 3

```lean
induction b with d hd
rw [mul_zero]
rw [mul_zero]
rw [add_zero]
rfl
rw [mul_succ]
rw [mul_succ]
rw [hd]
rw [add_succ]
rw [add_succ]
rw [add_assoc]
rw [add_comm d]
rw [← add_assoc]
rfl
```

### Level 4

```lean
induction b with d hd
rw [mul_zero]
rw [zero_mul]
rfl
rw [mul_succ]
rw [succ_mul]
rw [hd]
rfl
```

### Level 5

```lean
induction m with d hd
rw [mul_zero]
rfl
rw [mul_succ]
rw [succ_eq_add_one]
rw [hd]
rfl
```

### Level 6

```lean
rw [two_eq_succ_one]
rw [succ_mul]
rw [one_mul]
rfl
```

### Level 7

```lean
induction b with d hd
rw [zero_add]
rw [mul_zero]
rw [zero_add]
rfl
rw [mul_succ]
rw [succ_add]
rw [mul_succ]
rw [hd]
rw [add_assoc]
rw [add_assoc]
rw [add_comm a]
rfl
```

### Level 8

```lean
rw [mul_comm a]
rw [mul_comm b]
rw [← mul_add]
rw [mul_comm]
rfl
```

### Level 9

```lean
induction c with d hd
rw [mul_zero]
rw [mul_zero]
rw [mul_zero]
rfl
rw [mul_succ]
rw [mul_succ]
rw [hd]
rw [mul_add]
rfl
```

---

## Implication World

### Level 1

```lean
exact h1
```

### Level 2

```lean
rw [zero_add] at h
rw [zero_add] at h
exact h
```

### Level 3

```lean
apply h2 at h1
exact h1
```

### Level 4

```lean
rw [four_eq_succ_three] at h
rw [← succ_eq_add_one] at h
apply succ_inj at h
exact h
```

### Level 5

```lean
apply succ_inj
rw [succ_eq_add_one]
rw [← four_eq_succ_three]
exact h
```

### Level 6

```lean
intro h
exact h
```

### Level 7

```lean
intro a
rw [← succ_eq_add_one] at a
rw [← succ_eq_add_one] at a
apply succ_inj at a
exact a
```

### Level 8

```lean
apply h2 at h1
exact h1
```

### Level 9

```lean
intro h
rw [one_eq_succ_zero] at h
apply zero_ne_succ at h
exact h
```

### Level 10

```lean
symm
apply zero_ne_one
```

### Level 11

```lean
rw [add_succ]
rw [add_succ]
rw [add_zero]
intro h
repeat apply succ_inj at h
apply zero_ne_succ at h
exact h
```

---

## Power World

### Level 1

```lean
rw [pow_zero]
rfl
```

### Level 2

```lean
rw [pow_succ]
rw [mul_zero]
rfl
```

### Level 3

```lean
rw [one_eq_succ_zero]
rw [pow_succ]
rw [pow_zero]
rw [one_mul]
rfl
```

### Level 4

```lean
induction m with h hd
rw [pow_zero]
rfl
rw [pow_succ]
rw [hd]
rw [mul_one]
rfl
```

### Level 5

```lean
rw [two_eq_succ_one]
rw [pow_succ]
rw [pow_one]
rfl
```

### Level 6

```lean
induction m with h hd
rw [zero_add]
rw [pow_zero]
rw [one_mul]
rfl
rw [succ_add]
rw [pow_succ]
rw [hd]
rw [pow_succ]
rw [mul_assoc]
rw [mul_assoc]
rw [mul_comm (a ^ n) a]
rfl
```

### Level 7

```lean
induction n with h hd
repeat rw [pow_zero]
rw [mul_one]
rfl
repeat rw [pow_succ]
rw [hd]
rw [mul_assoc]
rw [mul_assoc]
rw [mul_comm (b ^ h) (a * b)]
rw [mul_comm (b ^ h) b]
rw [← mul_assoc]
rw [← mul_assoc]
rw [← mul_assoc]
rw [← mul_assoc]
rfl
```

### Level 8

```lean
induction n with h hd
rw [pow_zero]
rw [mul_zero]
rw [pow_zero]
rfl
rw [mul_succ]
rw [pow_add]
rw [pow_succ]
rw [hd]
rfl
```

### Level 9

```lean
rw [pow_two]
rw [mul_add]
repeat rw [pow_two]
repeat rw [add_mul]
rw [two_mul]
rw [add_mul]
rw [mul_comm b a]
rw [add_comm (a * b) (b * b)]
rw [← add_assoc]
rw [← add_assoc]
rw [add_assoc (a * a) (a * b) (b * b)]
rw [add_comm (a * b) (b * b)]
rw [← add_assoc]
rfl
```

### Level 10

Fermat's Last Theorem. Not solvable with the game's tools, so skipped.

---

## Algorithm World

### Level 1

```lean
repeat rw [← add_assoc]
rw [add_comm a b]
rfl
```

### Level 2

```lean
rw [add_assoc]
rw [add_assoc]
rw [add_comm b (c + d)]
rw [← add_assoc]
rw [← add_assoc]
rw [← add_assoc]
rfl
```

### Level 3

```lean
simp [add_left_comm, add_comm]
```

### Level 4

```lean
simp_add
```

### Level 5

```lean
rw [← pred_succ a]
rw [← pred_succ b]
rw [h]
rfl
```

### Level 6

```lean
intro h
rw [← is_zero_succ a]
rw [h]
rw [MyNat.is_zero.eq_def]
trivial
```

### Level 7

```lean
contrapose h
apply succ_inj at h
trivial
```

### Level 8

```lean
decide
```

### Level 9

```lean
decide
```
