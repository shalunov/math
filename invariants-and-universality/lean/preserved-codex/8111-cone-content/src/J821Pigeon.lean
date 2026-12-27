import J821Avoid
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def OneOne (f : Fn M) (n : N M) :=
  ∀ i j, i < n → j < n → f i = f j → i = j

def NoCrowd (n : N M) :=
  ∀ (m : N M) (u : M.obj), (∀ i, i < m → val M u i < n) →
    OneOne (val M u) m → m ≤ n

theorem squeeze {f : Fn M} (h : Inside f) {m n : N M}
    (e : ∀ i, i < S m → f i < S n) (a : OneOne f (S m)) :
    ∃ g : Fn M, Inside g ∧ (∀ i, i < m → g i < n) ∧ OneOne g m := by
  let g := fun i => if f i = n then f m else f i
  have l (i) (u : i < m) : i < S m := trans u (next _)
  have ne (i) (u : i < m) : f i ≠ f m := fun t => ne_of_lt u (a _ _ (l i u) (next m) t)
  refine ⟨g,?_,fun i d => ?_,fun i j d k r => ?_⟩
  · obtain ⟨_,rfl⟩ := h.repr
    apply graph_exists; unfold g; fd
  · unfold g; split
    next p => exact (ltS.mp (e m (next _))).resolve_left (fun z => ne i d (p.trans z.symm))
    next p => exact (ltS.mp (e i (l i d))).resolve_left p
  · unfold g at r
    split at r <;> split at r
    · rename_i y z; exact a i j (l i d) (l j k) (y.trans z.symm)
    · exact (ne j k r.symm).elim
    · exact (ne i d r).elim
    · exact a i j (l i d) (l j k) r

theorem no_crowd (n : N M) : NoCrowd n := by
  apply D.ind (r:=NoCrowd) _ _ _ n
  · unfold NoCrowd OneOne; fd
  · intro m f a _
    exact (total m 0).resolve_right fun e => lt0 _ (a _ e)
  · intro i ih m u a b
    rcases casesN m with rfl|⟨l,rfl⟩
    · exact zle _
    obtain ⟨g,⟨v,h⟩,r,t⟩ := squeeze (fnVal M u) a b
    exact monoS (ih l v (by rwa [h.fun_eq]) (by rwa [h.fun_eq]))

theorem pigeon {f : Fn M} (h : Inside f) {m n : N M}
    (e : ∀ i, i < m → f i < n) (a : OneOne f m) : m ≤ n := by
  obtain ⟨u,rfl⟩ := h.repr
  exact no_crowd n m u e a

def LocalPred (M : Model.{u}) (P : N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M}, Num A i → D A (fun a => P (i a))
def Family (A : Ctx M Γ) (P : Γ → N M → Prop) :=
  D A.up (fun p => P p.1 (asN M p.2))

theorem Family.rep {P : Γ → N M → Prop} (h : Family A P) :
    ∃ t : Γ → Fn M, FnV A t ∧ ∀ a i, P a i ↔ t a i = 1 := by
  refine ⟨fun a n => if P a n then 1 else 0,Num.cond h (Num.const _) (Num.const _),?_⟩
  intro a n
  by_cases e : P a n <;> simp [e,Ne.symm nz]

theorem Family.up {P : Γ → N M → Prop} (h : Family A P) :
    Family A.up (fun a => P a.1) := by
  obtain ⟨t,u,r⟩ := h.rep
  exact ((u.up.up.call (Num.norm (V.last A.up))).eq
    (Num.const _)).congr fun _ => (r _ _).symm

theorem Family.test {P : Γ → N M → Prop} (h : Family A P) (b : Num A i) :
    D A (fun a => P a (i a)) := by
  obtain ⟨t,u,r⟩ := h.rep
  exact ((u.call b).eq (Num.const _)).congr fun _ => (r _ _).symm

theorem Family.fixed {P : Γ → N M → Prop} (h : Family A P) (a : Γ) :
    LocalPred M (P a) := by
  obtain ⟨t,u,r⟩ := h.rep
  intro Δ B j b
  exact (((FnV.fixed (u.internal a)).call b).eq (Num.const _)).congr fun _ => (r _ _).symm

def Bounded (P : N M → Prop) := ∃ n, ∀ i, P i → i < n
def Lists (P : N M → Prop) (n : N M) (f : Fn M) :=
  OneOne f n ∧ ∀ x, P x ↔ ∃ i, i < n ∧ f i = x
def Card (P : N M → Prop) (n : N M) := ∃ u, Lists P n (val M u)
def count (P : N M → Prop) := pick 0 (Card P)

theorem cardD {P : Γ → N M → Prop} (h : Family A P) (b : Num A i) :
    D A (fun a => Card (P a) (i a)) := by
  unfold Card Lists OneOne
  apply D.ex; apply D.and
  · fd
  · apply D.allN; apply D.iff (h.up.up.test (Num.norm (V.last _))); fd

theorem countD {P : Γ → N M → Prop} (h : Family A P) :
    Num A (fun a => count (P a)) :=
  Num.pick (r:=fun a n => Card (P a) n) (cardD h.up (Num.norm (V.last A)))

end IU821FO

