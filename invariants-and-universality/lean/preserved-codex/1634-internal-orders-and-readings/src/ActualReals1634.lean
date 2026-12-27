import RealRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
/- Construct the injection as an element of the *same* extension,
by Separation on its product with its full power set of omega. -/
variable {A : Type (u+1)} {e : Env M A} {a b n d t w : A → ZFSet.{u}} (U : Space M)

def markTest (ha : Slot e a) (hn : Slot e n) (hd : Slot e d) (ht : Slot e t) :
    Test e (fun v => pair (pair (a v) (n v)) (d v) ∈ t v) := by
  apply (Test.ex ((Test.pairIs U ha.up hn.up Slot.new).and
    (Test.edge U Slot.new hd.up ht.up))).iff_of
  intro v hv
  constructor
  · rintro ⟨u,_,hu,h⟩
    dsimp only at hu h
    rwa [hu] at h
  exact fun h => ⟨_,U.pairing (ha.inside hv) (hn.inside hv),rfl,h⟩

def RealRow (t a b : ZFSet.{u}) := ∀ n ∈ omega, n ∈ b ↔ pair (pair a n) one ∈ t

def rowTest (ha : Slot e a) (hb : Slot e b) (hd : Slot e d) (ht : Slot e t) (hw : Slot e w) :
    Test e (fun v => ∀ i ∈ w v, i ∈ b v ↔ pair (pair (a v) i) (d v) ∈ t v) :=
  Test.every U hw ((Test.mem Slot.new hb.up).iff (markTest U ha.up Slot.new hd.up ht.up))

variable {K T : ZFSet.{u}}

def SplitRows (K T : ZFSet.{u}) := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Different a b T

def Bank (M K T : ZFSet.{u}) :=
  ∃ Y, Pow M omega Y ∧ ∃ f ∈ M, Injects K Y f ∧
    ∀ a ∈ K, ∀ b ∈ Y, pair a b ∈ f ↔ RealRow T a b

include U in
theorem bank (hk : K ∈ M) (hw : omega ∈ M) (ht : T ∈ M)
    (hf : IsFunc (prod K omega) digits T) (hs : SplitRows K T) : Bank M K T := by
  have ho : one.{u} ∈ M := singleton_in U (U.down hw omega_zero)
  obtain ⟨Y,hY,hy⟩ := U.power hw
  let f := relation K Y (RealRow T)
  have v := (two ht hw).cons ho
  have v' := (v.cons hY).cons hk
  have fm : f ∈ M := relation_mem U hk hY v
    (rowTest U Slot.new.up Slot.new (parameter v' 2).up.up (parameter v' 3).up.up
      (parameter v' 4).up.up)
  have uniq {x y z} (h1 : pair x y ∈ f) (h2 : pair x z ∈ f) : y = z := by
    obtain ⟨_,h1,hy1⟩ := rel_mem.mp h1
    obtain ⟨_,h2,hy2⟩ := rel_mem.mp h2
    exact ZFSet.ext fun i => ⟨fun hi =>
      (hy2 i (((hy y).mp h1).2 hi)).mpr ((hy1 i (((hy y).mp h1).2 hi)).mp hi),
      fun hi => (hy1 i (((hy z).mp h2).2 hi)).mpr ((hy2 i (((hy z).mp h2).2 hi)).mp hi)⟩
  refine ⟨Y,⟨hY,hy⟩,f,fm,⟨⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩,?_⟩
  · intro a ha
    have p := v.cons (U.down hk ha)
    obtain ⟨r,hr,hr'⟩ := select U hw p
      (markTest U (parameter p 0) input (parameter p 1) (parameter p 2))
    have h : pair a r ∈ f := rel_mem.mpr ⟨ha,(hy _).mpr
      ⟨hr,fun n hn => ((hr' n).mp hn).1⟩,fun n hn => (hr' n).trans (and_iff_right hn)⟩
    exact ⟨_,h,fun _ h' => uniq h' h⟩
  · intro a b r ar br
    obtain ⟨ha,_,ea⟩ := rel_mem.mp ar
    obtain ⟨hb,_,eb⟩ := rel_mem.mp br
    by_contra ne
    obtain ⟨n,hn,z,o⟩ := hs a ha b hb ne
    exact zero_ne_one (func_single hf z ((ea n hn).mp ((eb n hn).mpr o)))
  exact fun a ha b hb => ⟨fun h => (rel_mem.mp h).2.2,fun h => rel_mem.mpr ⟨ha,hb,h⟩⟩

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem split_generic (B : GroundZF M) (hw : omega ∈ M) (hk : K ∈ M)
    (h : IsCohen M (prod K omega) omega P) (g : Generic P G)
    (rd : ∀ z, z ∈ T ↔ ∃ p ∈ G, z ∈ p.val) : SplitRows K T := by
  intro a ha b hb ne
  obtain ⟨p,hp,n,hn,z,o⟩ := IsCohen.separates h B hw hk g ha hb ne
  exact ⟨n,hn,(rd _).mpr ⟨p,hp,z⟩,(rd _).mpr ⟨p,hp,o⟩⟩

end IU1634.Internal
