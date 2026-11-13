import CoreFi
open CoreFi Cslib

namespace T7

-- BootSound.eq_of_perm_of_pairwise is core's `List.Perm.eq_of_pairwise`
example {α : Type*} {r : α → α → Prop}
    (asymm : ∀ a b, r a b → r b a → False) {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun a b _ _ hab hba => (asymm a b hab hba).elim) h₁ h₂

-- so InitWf.bootOrder_unique needs no private list lemma
example {prog : Program} (hinit : InitWf prog) {l : List PDId}
    (hperm : l.Perm prog.pds.toList)
    (hs : l.Pairwise fun p q => priorityOf prog q < priorityOf prog p) :
    l = bootOrder prog :=
  (hperm.trans (bootOrder_perm prog).symm).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) hs hinit.bootOrder_sorted

-- straight_localTr_size: the five structural cases are one line each
example {env : FnEnv} {N : ChanId → ℕ} {s s' : LocalState}
    {l : LocalLabel} (h : LocalTr env N s l s') (hs : s.proc.straight) :
    s'.proc.straight ∧ s'.proc.size < s.proc.size := by
  induction h with
  | divStep | muUnfold _ _ => exact hs.elim
  | evtComp | evtSend _ _ | evtLoss _ _ | evtRecv _ => exact ⟨hs, by simp [Proc.size]⟩
  | guardT _ _ ih => exact ⟨(ih hs).1, by have := (ih hs).2; simp only [Proc.size] at *; omega⟩
  | extL _ ih => exact ⟨(ih hs.1).1, by have := (ih hs.1).2; simp only [Proc.size] at *; omega⟩
  | extR _ ih => exact ⟨(ih hs.2).1, by have := (ih hs.2).2; simp only [Proc.size] at *; omega⟩
  | seqStep _ ih =>
    exact ⟨⟨(ih hs.1).1, hs.2⟩, by have := (ih hs.1).2; simp only [Proc.size] at *; omega⟩
  | seqTerm _ _ ih => exact ⟨(ih hs.2).1, by have := (ih hs.2).2; simp only [Proc.size] at *; omega⟩

end T7
