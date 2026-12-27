import Clock1795

/-! A finite-initial-segment argument puts the entire orbit of an
internal transition on K in V. The witnessing graph at each finite
stage is obtained by separation, without external countable choice in V. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 

namespace Coding
variable (C : Coding V O K Rl) (N : Clock O) {f : S.{u}} {u : ℕ → S.{u}}

theorem initial (c : Frame V m) (hu : ∀ n, u n ∈ K) (n : ℕ) :
    ∃ s ∈ C.streams, ∀ i ≤ n, pairSet (N.tick i) (u i) ∈ s := by
  induction n with
  | zero =>
    have l : Relation c (fun _ y => y.Equiv (u 0)) :=
      fun _ y => y.eq (con c (c.down C.kappa (hu 0)))
    obtain ⟨s,hs,g,e⟩ := l.graph C.omega C.kappa (fun _ _ =>
      ⟨⟨_,hu 0,.refl _⟩,fun _ _ _ _ a b => a.trans b.symm⟩)
    refine ⟨s,(C.funs _ hs).mpr g,fun i hi => ?_⟩
    have he : i = 0 := by omega
    subst i
    exact (e _ (N.mem _) _ (hu _)).mpr (.refl _)
  | succ n ih =>
    obtain ⟨s,hs,p⟩ := ih
    have sf := (C.funs _ (c.down C.streamsIn hs)).mp hs
    let r (i y : S.{u}) := (i.Equiv (N.tick (n+1)) ∧ y.Equiv (u (n+1))) ∨
      (¬i.Equiv (N.tick (n+1)) ∧ pairSet i y ∈ s)
    have l : Relation c r := by
      intro A R x y a b
      have e := a.eq (con c (c.down C.omega (N.mem (n+1))))
      exact (e.and (b.eq (con c (c.down C.kappa (hu _))))).or
        (e.neg.and ((con c (c.down C.streamsIn hs)).edge a b))
    have t : MapsTo O K r := by
      intro i hi
      by_cases e : i.Equiv (N.tick (n+1))
      · simp only [r,e,true_and,not_true_eq_false,false_and,or_false]
        exact ⟨⟨_,hu _,.refl _⟩,fun _ _ _ _ a b => a.trans b.symm⟩
      simpa only [r,e,false_and,not_false_eq_true,true_and,false_or] using sf.2 i hi
    obtain ⟨z,hz,g,e⟩ := l.graph C.omega C.kappa t
    refine ⟨z,(C.funs _ hz).mpr g,fun i hi => (e _ (N.mem i) _ (hu i)).mpr ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h|h
    · exact .inr ⟨fun k => PSet.mem_irrefl _
        ((PSet.Mem.congr_left k).mp ((N.lt _ _).mpr h)),p i (by omega)⟩
    subst i
    exact .inl ⟨.refl _,.refl _⟩

def path (O K root a f n s : S.{u}) :=
  pairSet root a ∈ s ∧ ∀ i ∈ O, i ∈ n → ∀ j ∈ O, next O i j →
    ∃ x ∈ K, ∃ y ∈ K, pairSet i x ∈ s ∧ pairSet x y ∈ f ∧ pairSet j y ∈ s

include C in
theorem pathD {root a₀ : S.{u}} (c : Frame V m) (hr : root ∈ O) (ha : a₀ ∈ K) (hf : f ∈ V)
    (ht : T c R t) (hs : T c R s) :
    D c R (fun z => path O K root a₀ f (t z) (s z)) :=
  (hs.edge (con c (c.down C.omega hr)) (con c (c.down C.kappa ha))).and
    ((con c C.omega).all (((var c).mem ht.wk).imp
      ((con c C.omega).all ((nextD C.omega (var c).wk (var c)).imp
        ((con c C.kappa).some ((con c C.kappa).some
          ((hs.wk.wk.wk.wk.edge (var c).wk.wk.wk (var c).wk).and
            (((con c hf).edge (var c).wk (var c)).and
              (hs.wk.wk.wk.wk.edge (var c).wk.wk (var c))))))))))

theorem orbit (c : Frame V m) (hu : ∀ n, u n ∈ K) (hf : f ∈ V)
    (funF : SetFunction K K f) (step : ∀ n, pairSet (u n) (u (n+1)) ∈ f) :
    ∃ s ∈ C.streams, ∀ i, pairSet (N.tick i) (u i) ∈ s := by
  let r (i b : S.{u}) := ∃ s ∈ C.streams,
    path O K (N.tick 0) (u 0) f i s ∧ pairSet i b ∈ s
  have d : Relation c r := fun x y => (con c C.streamsIn).some
    ((C.pathD c (N.mem 0) (hu 0) hf x.wk (var c)).and ((var c).edge x.wk y.wk))
  have one (n : ℕ) : r (N.tick n) (u n) := by
    obtain ⟨s,hs,g⟩ := C.initial N c hu n
    refine ⟨s,hs,⟨g _ (Nat.zero_le _),?_⟩,g _ le_rfl⟩
    intro i hi h j hj a
    obtain ⟨k,e⟩ := N.enum i hi
    have h' := (N.lt _ _).mp ((PSet.Mem.congr_left e).mp h)
    have e' := N.succEq e hj a
    exact ⟨_,hu k,_,hu (k+1),(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mpr
      (g _ h'.le),step k,(PSet.Mem.congr_left (pairSet_congr e' (.refl _))).mpr
        (g _ (by omega))⟩
  have uniq (n : ℕ) (b) (hb : b ∈ K) (r' : r (N.tick n) b) : b.Equiv (u n) := by
    obtain ⟨s,hs,p,h⟩ := r'
    have sf := (C.funs _ (c.down C.streamsIn hs)).mp hs
    have run (i) (hi : i ≤ n) : pairSet (N.tick i) (u i) ∈ s := by
      induction i with
      | zero => exact p.1
      | succ i ih =>
        obtain ⟨x,hx,y,hy,e,a,b'⟩ := p.2 _ (N.mem i) ((N.lt _ _).mpr (by omega))
          _ (N.mem (i+1)) (N.succ i)
        have ex := (sf.2 _ (N.mem i)).2 _ hx _ (hu i) e (ih (by omega))
        have ey := (funF.2 _ (hu i)).2 _ hy _ (hu (i+1))
          ((PSet.Mem.congr_left (pairSet_congr ex (.refl _))).mp a) (step i)
        exact (PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mp b'
    exact (sf.2 _ (N.mem n)).2 _ hb _ (hu n) h (run n le_rfl)
  have maps : MapsTo O K r := by
    intro i hi
    obtain ⟨n,e⟩ := N.enum _ hi
    have q (x) (hx : x ∈ K) := d.congr (c.down C.omega hi) (c.down C.kappa hx) e (.refl _)
    exact ⟨⟨_,hu n,(q _ (hu n)).mpr (one n)⟩,fun _ ha _ hb p v =>
      (uniq _ _ ha ((q _ ha).mp p)).trans (uniq _ _ hb ((q _ hb).mp v)).symm⟩
  obtain ⟨s,hs,g,e⟩ := d.graph C.omega C.kappa maps
  exact ⟨_,(C.funs _ hs).mpr g,fun i => (e _ (N.mem i) _ (hu i)).mpr (one i)⟩

end Coding

end IU1795.Ordinary
end
