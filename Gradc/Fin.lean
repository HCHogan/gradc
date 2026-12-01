/-!
# Maps out of `Fin`

`scons x f` puts `x` at index 0 and shifts `f` up by one. The same operation
extends a renaming under a binder, a substitution under a binder, and a grade
vector with the grade of a new variable, so it is defined once here.
-/

namespace Gradc

universe u

/-- Extend a map out of `Fin n` with `x` at index 0. -/
def scons {α : Sort u} {n : Nat} (x : α) (f : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨i + 1, h⟩ => f ⟨i, Nat.lt_of_succ_lt_succ h⟩

section
variable {α : Sort u} {n : Nat}

@[simp] theorem scons_zero (x : α) (f : Fin n → α) : scons x f 0 = x := rfl

@[simp] theorem scons_succ (x : α) (f : Fin n → α) (i : Fin n) :
    scons x f i.succ = f i := rfl

theorem scons_eta (f : Fin (n + 1) → α) : scons (f 0) (fun i => f i.succ) = f := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

theorem comp_scons {β : Sort u} (g : α → β) (x : α) (f : Fin n → α) :
    (fun i => g (scons x f i)) = scons (g x) (fun i => g (f i)) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

end

end Gradc
