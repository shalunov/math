import IU13BTCompare

/-! Membership-language Separation for the complete one-letter test,
including both incompatible stem directions at the specified index. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
open IU13B.Numeric

namespace Expr
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A

def test (A N P G k s d R j h w : Tm) :=
  both (sub w d) (both (exm fun t => both (member (op j t) N) (sub t d))
    (negation (either
      (both (member (op s j) P) (Ab h fun z => exm fun y =>
        both (member (op z y) A) (Tables.Syntax.yes G s j z y)))
      (both (member (op j s) P) (each k R fun _ x y => Tables.Syntax.yes G j s x y)))))

def level (n A E V X N P G s k i z : Tm) :=
  Eb n fun d => exm fun R => exm fun w => exm fun j => exm fun h =>
    both (equal z (op d R)) (both (member (op i (op w (op j h))) V)
      (both (shape X k d R) (both (member i d) (both (distinct k R)
        (both (aligns E k i d R) (test A N P G k s d R j h w))))))

def levels : Formula :=
  (fun (n A E V X N P G p : Tm) => Eb n fun s => Eb n fun k => Eb n fun i => exm fun z =>
    both (equal p (op s (op k (op i z)))) (level n A E V X N P G s k i z))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) (bound 6) (bound 7) (bound 8) 9

theorem levels_ok : levels.Scoped 9 := by decide
end Expr

def Level (M A E V s k i z : Z) :=
  ∃ d ∈ omegaSet, ∃ R ∈ M, ∃ w ∈ M, ∃ j ∈ M, ∃ h ∈ M,
    z = pair d R ∧ pair i (pair w (pair j h)) ∈ V ∧
    Shape M k d R ∧ i ∈ d ∧ Distinct M k R ∧ Aligns M E k i d R ∧ Test M A k s d R j h w

structure Inputs (g : Ground) (a : Assignment) (e : Enum) (v : ℕ → Second) : Prop where
  ma : graph a ∈ g.M
  me : graphSeq e ∈ g.M
  mv : seqCode (sndCode ∘ v) ∈ g.M
  lists : Lists e a
  cover : ∀ i, Dom a (v i)

variable {g : Ground} {a : Assignment} {e : Enum} {v : ℕ → Second}

theorem level_iff (l : Inputs g a e v) (hg : grid ∈ g.M) (s : Stem) (k i : ℕ)
    {z : Z} (m : z ∈ g.M) :
    Level g.M (graph a) (graphSeq e) (seqCode (sndCode ∘ v))
      (idOf s) (digit k) (digit i) z ↔
      ∃ f : Frame k, z = f.key ∧ Good a e v s i f := by
  have pv : pair (digit i) (sndCode (v i)) ∈ seqCode (sndCode ∘ v) :=
    (seqCode_iff _ _ _).mpr rfl
  constructor
  · rintro ⟨d,hd,R,mr,w,_,j,_,h,_,rfl,p,u,b,c,x,y⟩
    obtain ⟨n,rfl⟩ := mem_range.mp hd
    obtain ⟨f,q⟩ := (shape_iff g.P mr).mp u
    obtain ⟨t,rfl⟩ := pair_inj.mp q
    obtain rfl := digit_inj t
    obtain ⟨rfl,t'⟩ := pair_inj.mp ((seqCode_iff _ i _).mp p)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t'
    exact ⟨_,rfl,inside.mp b,(distinct_iff g.P mr).mp c,
      (aligns_iff g.P l.me (f := f) mr).mp x,
      (test_iff g hg l.ma (l.cover i) s (f := f) mr).mp y⟩
  · rintro ⟨f,rfl,b,c,x,y⟩
    have mr := (parts g.P m).2
    obtain ⟨mw,t⟩ := parts g.P (parts g.P (g.P.down l.mv pv)).2
    obtain ⟨mj,mh⟩ := parts g.P t
    exact ⟨_,mem_omegaSet _,_,mr,_,mw,_,mj,_,mh,rfl,pv,(shape_iff g.P mr).mpr ⟨f,rfl⟩,
      inside.mpr b,(distinct_iff g.P mr).mpr c,(aligns_iff g.P l.me (f := f) mr).mpr x,
      (test_iff g hg l.ma (l.cover i) s (f := f) mr).mpr y⟩

def Levels (a : Assignment) (e : Enum) (v : ℕ → Second) (D : Z) :=
  ∀ (s : Stem) (k i : ℕ) (z : Z),
    pair (idOf s) (pair (digit k) (pair (digit i) z)) ∈ D ↔
      ∃ f : Frame k, z = f.key ∧ Good a e v s i f

set_option maxHeartbeats 800000 in
theorem levels_mem (l : Inputs g a e v) (sep : Separates g.M) (rep : Replaces g.M) :
    ∃ D ∈ g.M, Levels a e v D := by
  have hb := g.B.checkFragment g.P
  have n := g.U.omega_mem
  obtain ⟨mx,ma,_⟩ := banks g sep
  obtain ⟨_,mp,mg⟩ := all_tables g sep rep
  have mt := machine_mem g sep rep span_PR
  have m := hb.prod n (hb.prod n (hb.prod n ma))
  have cv : Params g.M [grid,prefixes,machine span,pairs,seqCode (sndCode ∘ v),
      graphSeq e,graph a,omegaSet] :=
    cons (cons (cons (cons (cons (cons (cons (cons (by simp [Params]) n) l.ma) l.me)
      l.mv) mx) mt) mp) mg
  have cut' : DecisionFormula.Separate g.M (prod omegaSet (prod omegaSet (prod omegaSet alphabet)))
      (fun p => ∃ s ∈ omegaSet, ∃ k ∈ omegaSet, ∃ i ∈ omegaSet, ∃ z ∈ g.M,
        p = pair s (pair k (pair i z)) ∧ Level g.M (graph a) (graphSeq e)
          (seqCode (sndCode ∘ v)) s k i z) :=
    cut g.P g.B sep _ cv _ Expr.levels_ok m
  obtain ⟨D,md,d⟩ := cut'
  refine ⟨_,md,fun s k i z => ?_⟩
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,_,mz,t,q⟩ := ((d _ (g.P.down md h)).mp h).2
    obtain ⟨rfl,t₁⟩ := pair_inj.mp t
    obtain ⟨rfl,t₂⟩ := pair_inj.mp t₁
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t₂
    exact (level_iff l mg s k i mz).mp q
  · rintro ⟨f,rfl,h⟩
    have b := pair_mem_prod.mpr ⟨mem_omegaSet (number s),pair_mem_prod.mpr
      ⟨mem_omegaSet k,pair_mem_prod.mpr ⟨mem_omegaSet i,in_alphabet f⟩⟩⟩
    have mz := g.P.down ma (in_alphabet f)
    exact (d _ (g.P.down m b)).mpr ⟨b,_,mem_omegaSet _,_,mem_omegaSet _,_,mem_omegaSet _,
      _,mz,rfl,(level_iff l mg s k i mz).mpr ⟨f,rfl,h⟩⟩

end IU13B.Search
