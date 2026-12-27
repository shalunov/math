import IU863Modulus
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Prefix
variable {G : M.obj} {C E U a b : Real M} {n m k : N M}
variable {I : Real M → Fn M}

def slot (G : M.obj) (C E : Real M) (m : N M) (a : Real M) (i : N M) :=
  cp (label G C E a i) (Cyl (recd G a i) m)

def Fill (G : M.obj) (C E U : Real M) (I : Real M → Fn M) (n k m p v : N M) :=
  ∃ (a : Real M) (i : N M), Domain U k a ∧ i < n ∧
    p = slot G C E m a i ∧ I a i = v

theorem fillD (G : M.obj) (C E U : Real M) (h : Numeric M I) (n k m : N M)
    (p : Num A i) (v : Num A j) :
    D A (fun t => Fill G C E U I n k m (i t) (j t)) := by
  apply D.exR; apply D.exN
  let a := RV.view (V.last A).up
  let b := Num.norm (V.last A.up)
  exact (domainD U k a).and ((b.lt (Num.const n)).and
    ((p.up.up.eq ((labelD _ _ _ a b).cp (cylD (recdD _ a b) (Num.const m)))).and
      ((h a b).eq v.up.up)))

theorem fill_unique (p : Patch G C E U I n k)
    (w : ∀ i, i < n → WorksAt G C E U I k i m) {t r s : N M}
    (v : Fill G C E U I n k m t r) (u : Fill G C E U I n k m t s) : s = r := by
  obtain ⟨a,i,d,l,rfl,rfl⟩ := v
  obtain ⟨b,j,e,h,z,rfl⟩ := u
  obtain ⟨f,g⟩ := cp_inj z
  have a' := (numbered_inverse p.graph p.fibers _ _ _ (tagged p.graph (p.good a d) l)).2.2
  have b' := (numbered_inverse p.graph p.fibers _ _ _ (tagged p.graph (p.good b e) h)).2.2
  have eq : i = j := a'.symm.trans ((congrArg (fun x => lo (hi x)) f).trans b')
  subst j
  have v : InCyl (recd G b i) (Cyl (recd G a i) m) := by rw [g]; exact own _ _
  exact Classical.byContradiction (fun q => (w i l).2 a b
    ⟨d,e,f,agreeCyl v,Ne.symm q⟩)

def lookup (T m t : N M) (r : Real M) := look T (cp t (Cyl r m))

theorem lookup_computes (r : Real M) (T m t : N M) :
    Computes (bit r) (fun _ => lookup T m t r) := by
  have d := Computes.self (bitIn r)
  exact (Computes.kon T).look ((Computes.kon t).pair ((Computes.kon m).tab
    (r:=fun _ => bit r) (d.ap Computes.ident.right)))

/-- A single table of model-natural length. Both the label and
the record prefix are arguments of the same bounded array. -/
theorem make_table (p : Patch G C E U I n k) (v : Numeric M I) :
    ∃ m T : N M, ∀ a i, Domain U k a → i < n →
      lookup T m (label G C E a i) (recd G a i) = I a i := by
  obtain ⟨m,w⟩ := p.common v
  obtain ⟨l,r⟩ := (level_count (M:=M) m).bounded
  let f := fun t => pick 0 (Fill G C E U I n k m t)
  have d : Inside f := graph_exists (Num.pick
    (r:=fun a => Fill G C E U I n k m (asN M a))
    (fillD _ _ _ _ v n k m (Num.norm (V.root M)).up (Num.norm (V.last _))))
  refine ⟨m,tab (S (cp m l)) f,fun a i q h => ?_⟩
  have u := (w i h).1 _ q
  have e : Cyl (recd G a i) m < l := r _ ⟨_,rfl⟩
  have b : slot G C E m a i < S (cp m l) := by
    apply ltS.mpr
    unfold slot cp
    have z := monoT (ll (monoL _ (le_of_lt u)) (monoR _ (le_of_lt e)))
    exact ll (monoL _ z) (monoR _ (le_of_lt e))
  have y : Fill G C E U I n k m (slot G C E m a i) (I a i) := ⟨a,i,q,h,rfl,rfl⟩
  exact (look_tab d b).trans (pick_spec y (fun _ s => fill_unique p w y s))
end Prefix

end IU863.Labels
end
