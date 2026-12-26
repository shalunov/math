import IU841Increment
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}
variable {z : d.ZF} {u v w r' : NatI z → Money z} {F G H' : M}


def CapAdd (d : Data M) (X F G i H : M) :=
  IU842.fn H (IU842.members X) (IU842.N d.w) ∧
  ∀ x a b r, IU842.G F x a → IU842.G G x b → IU842.G H x r →
    ((IU842.sub i b ∧ IU842.nsum d.z d.w a i r) ∨ (IU842.e b i ∧ IU842.nsum d.z d.w a b r))

theorem cappedAt (z : d.ZF) (ff : fn (el X) d.N F)
    (i : NatI z) (cap : CapAdd d X F G i.val H)
    {a b : NatI z} (xa : ap F x a.val) (xb : ap G x b.val) :
    ap H x (a + min b i).val := by
  obtain ⟨r,xr⟩ := cap.1.val (apTyped ff.1 xa).1
  rcases cap.2 x _ _ _ xa xb xr with ⟨ib,e⟩|⟨bi,e⟩
  · rw [min_eq_right (show i ≤ b from ib)]
    exact (zf842 z).sumUnique e (NN.add a i) ▸ xr
  · rw [min_eq_left (show b < i from bi).le]
    exact (zf842 z).sumUnique e (NN.add a b) ▸ xr

theorem capExists (z : d.ZF) (ff : fn (el X) d.N F) (fg : fn (el X) d.N G)
    (i : NatI z) : ∃! H, CapAdd d X F G i.val H := by
  have : Nonempty M := ⟨d.z⟩
  let Z := zf842 z
  let P (a b r : M) := ((IU842.sub i.val b ∧ IU842.nsum d.z d.w a i.val r) ∨
    (IU842.e b i.val ∧ IU842.nsum d.z d.w a b r))
  have e (a b : NatI z) (r : M) : P a.val b.val r ↔ r = (a+min b i).val := by
    constructor
    · rintro (⟨ib,u⟩|⟨bi,u⟩)
      · rw [min_eq_right (show i ≤ b from ib)]
        exact Z.sumUnique u (NN.add _ _)
      · rw [min_eq_left (show b < i from bi).le]
        exact Z.sumUnique u (NN.add _ _)
    · rintro rfl
      rcases lt_or_ge b i with bi|ib
      · rw [min_eq_left bi.le]
        exact .inr ⟨bi,NN.add _ _⟩
      · rw [min_eq_right ib]
        exact .inl ⟨ib,NN.add _ _⟩
  obtain ⟨H,hH,rH⟩ := Z.assign X
    (fun x r => ∃ a b, IU842.G F x a ∧ IU842.G G x b ∧ P a b r) (by fm) d.N
    (by
      intro x xx
      obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 _ xx
      obtain ⟨b,⟨nb,xb⟩,_⟩ := fg.2 _ xx
      have iff' := e ⟨a,na⟩ ⟨b,nb⟩
      refine ⟨_,⟨a,b,xa,xb,(iff' _).mpr rfl⟩,?_⟩
      rintro y ⟨u,v,xu,xv,p⟩
      rw [apUnique ff xu xa,apUnique fg xv xb] at p
      exact (iff' _).mp p)
    (by
      rintro x y _ ⟨a,b,xa,xb,p⟩
      have eq := (e ⟨a,(apTyped ff.1 xa).2⟩ ⟨b,(apTyped fg.1 xb).2⟩ _).mp p
      rw [eq]
      exact ((⟨a,(apTyped ff.1 xa).2⟩ : NatI z) + min (⟨b,(apTyped fg.1 xb).2⟩ : NatI z) i).nat)
  refine ⟨H,⟨hH,?_⟩,?_⟩
  · intro x a b r xa xb xr
    obtain ⟨_,u,v,xu,xv,p⟩ := (rH _ _).mp xr
    rw [apUnique ff xa xu,apUnique fg xb xv]
    exact p
  · intro H' c
    apply Z.fnExt c.1 hH
    intro x r xr
    obtain ⟨a,⟨_,xa⟩,_⟩ := ff.2 _ (c.1.typed xr).1
    obtain ⟨b,⟨_,xb⟩,_⟩ := fg.2 _ (c.1.typed xr).1
    exact (rH _ _).mpr ⟨(c.1.typed xr).1,a,b,xa,xb,c.2 _ _ _ _ xa xb xr⟩

set_option maxHeartbeats 800000 in
theorem traceCost (z : d.ZF) (lm : IU842.law d.z d.w (allY X) m)
    (ff : fn (el X) d.N F) (fg : fn (el X) d.N G) (n : NatI z) :
    ∃ r : NatI z → Money z, tracked z r ∧ ∀ i : NatI z, ∀ H, CapAdd d X F G i.val H →
      ∀ u v, Counts z X m H u v → r i = v n := by
  have : Nonempty M := ⟨d.z⟩
  let Z := zf842 z
  let R (i y : M) := ∃ H, CapAdd d X F G i H ∧ CountsAt d X m H n.val y
  have defR : IU842.D₂ R := by fm
  have exists' (i : NatI z) : ∃! y, R i.val y := by
    obtain ⟨H,hH,un⟩ := capExists z ff fg i
    obtain ⟨u,v,c⟩ := countsExist z lm H
    refine ⟨_,⟨H,hH,(c.iffAt lm n _).mpr rfl⟩,?_⟩
    rintro b ⟨H',hH',cb⟩
    obtain rfl := un _ hH'
    exact (c.iffAt lm n _).mp cb
  obtain ⟨f,hf,ef⟩ := Z.assign d.w R defR (IU842.cut d.z d.w)
    (fun i ni => exists' ⟨i,ni⟩) (by
      rintro _ _ _ ⟨_,_,q,fq,_,nb,_⟩
      exact (fq.typed nb).2)
  let r (i : NatI z) := mass Z f i.val
  have ev (i : NatI z) : ap f i.val (r i).val := by
    unfold r IU842.mass
    obtain ⟨r,ir⟩ := hf.val i.nat
    have ex : ∃ b : Money z, IU842.G f i.val b.val := ⟨⟨r,(hf.typed ir).2⟩,ir⟩
    simp only [dite_eq_left ex]
    exact ex.choose_spec
  exact ⟨r,⟨f,hf,ev⟩,fun i H hH _ _ c => Mass.ext
    ((exists' i).unique ((ef _ _).mp (ev i)).2 ⟨H,hH,(c.iffAt lm n _).mpr rfl⟩)⟩
end
end IU841.Link
