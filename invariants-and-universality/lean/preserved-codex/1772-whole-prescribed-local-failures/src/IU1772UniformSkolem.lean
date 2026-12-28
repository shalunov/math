import IU1772UniformCandidates
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


def skolem (R U F s C A : ZFSet.{u}) := pairSep (LeastAt R U F s) (prod C A) U

theorem skolem_mem (W : Space N) (rm : R ∈ N) (um : U ∈ N) (fm : F ∈ N)
    (sm : s ∈ N) (cm : C ∈ N) (am : A ∈ N) : skolem R U F s C A ∈ N := by
  have v := ((two rm um).cons fm).cons sm
  let r := parameter v 2
  let f := parameter v 1
  exact relation W (W.prod cm am) um v _
    ((Test.edge W Slot.new.up Slot.new r.up.up).and
     (Test.someIn W (parameter v 0).up.up
       ((Test.edge W Slot.new.up Slot.new f.up.up.up).and
        (Test.every W (parameter v 3).up.up.up
          ((Test.edge W Slot.new.up.up.up Slot.new r.up.up.up.up).imp
            (Test.every W Slot.new.up (Test.edge W Slot.new.up Slot.new f.up.up.up.up.up).not))))))

def First (U F s x : ZFSet.{u}) (a : Nat → ZFSet.{u}) (φ : Sentence) :=
  x ∈ U ∧ Holds U (push x a) φ ∧ ∃ l ∈ s, pair x l ∈ F ∧
    ∀ z ∈ U, Holds U (push z a) φ → ∀ k ∈ l, pair z k ∉ F

theorem skolem_read (cc : c ∈ C) (va : v ∈ A) {φ : Sentence} {a : Nat → ZFSet.{u}}
    (read : ∀ z, pair (pair c v) z ∈ R ↔ z ∈ U ∧ Holds U (push z a) φ) :
    pair (pair c v) x ∈ skolem R U F s C A ↔ First U F s x a φ := by
  unfold skolem
  rw [rel_pair]
  constructor
  · rintro ⟨_,xu,h,l,ls,p,q⟩
    exact ⟨xu,((read _).mp h).2,l,ls,p,fun z zu m => q z zu ((read z).mpr ⟨zu,m⟩)⟩
  rintro ⟨xu,h,l,ls,p,q⟩
  exact ⟨pair_mem_prod.mpr ⟨cc,va⟩,xu,(read _).mpr ⟨xu,h⟩,l,ls,p,
    fun z zu m => q z zu ((read _).mp m).2⟩

theorem first_unique (os : OrdinalSet s) (idx : Injects U s F)
    {a : Nat → ZFSet.{u}} {φ : Sentence} (p : First U F s x a φ) (q : First U F s y a φ) :
    x = y := by
  obtain ⟨xu,hx,k,ks,xk,h⟩ := p
  obtain ⟨yu,hy,l,ls,yl,g⟩ := q
  rcases os.2.2 _ ks _ ls with m|e|m
  · exact (g _ xu hx _ m xk).elim
  · exact idx.2 _ _ _ (e ▸ xk) yl
  exact (h _ yu hy _ m yl).elim

theorem first_exists (os : OrdinalSet s) (idx : Injects U s F)
    {a : Nat → ZFSet.{u}} {φ : Sentence} :
    Holds U a (.ex φ) ↔ ∃! x, First U F s x a φ := by
  constructor
  · rintro ⟨x,xu,hx⟩
    obtain ⟨k,xk,_⟩ := idx.1.2 _ xu
    obtain ⟨l,⟨ls,⟨y,yu,hy,yl⟩,m⟩,_⟩ := os.least
      (d := fun j => ∃ z ∈ U, Holds U (push z a) φ ∧ pair z j ∈ F)
      ⟨k,(pair_mem_prod.mp (idx.1.1 xk)).2,x,xu,hx,xk⟩
    have p : First U F s y a φ :=
      ⟨yu,hy,l,ls,yl,fun z zu h i il zi => m i il ⟨z,zu,h,zi⟩⟩
    exact ⟨y,p,fun _ q => first_unique os idx q p⟩
  rintro ⟨x,⟨xu,hx,_⟩,_⟩
  exact ⟨x,xu,hx⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
