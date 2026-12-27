import IU1772SignedStep
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}

/-! Membership coding of the block ν·x ≤ γ < ν·x+ν by an isomorphism
between γ and x copies of ν followed by k for some k ∈ ν. Every
isomorphism witness and the sum domain itself are ground members. -/
def Lex (M a b : ZFSet.{u}) :=
  ComparePairs M a b fun x y z w => x ∈ z ∨ (x = z ∧ y ∈ w)

def SumDomain (n x k A : ZFSet.{u}) :=
  (∀ a ∈ A, a ∈ prod x n ∨ ∃ y ∈ k, a = pair x y) ∧
  (∀ i ∈ x, ∀ j ∈ n, pair i j ∈ A) ∧ ∀ j ∈ k, pair x j ∈ A

theorem domain_eq : SumDomain n x k A ↔ A = prod x n ∪ prod {x} k := by
  constructor
  · rintro ⟨h,l,r⟩
    apply ZFSet.ext
    intro z
    rw [mem_union]
    constructor
    · intro e
      refine (h z e).imp_right ?_
      rintro ⟨a,ha,rfl⟩
      exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,ha⟩
    · rintro (e|e)
      · obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp e
        exact l _ ha _ hb
      · obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp e
        rw [mem_singleton.mp ha]
        exact r _ hb
  · rintro rfl
    refine ⟨?_,fun _ a _ b => mem_union.mpr (.inl (pair_mem_prod.mpr ⟨a,b⟩)),
      fun _ b => mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,b⟩))⟩
    intro z hz
    refine (mem_union.mp hz).imp_right ?_
    intro e
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp e
    exact ⟨_,hb,congrArg (fun u => pair u b) (mem_singleton.mp ha)⟩

def Increasing (M g A F : ZFSet.{u}) :=
  ∀ i ∈ g, ∀ j ∈ g, ∀ a ∈ A, ∀ b ∈ A, pair i a ∈ F → pair j b ∈ F →
    (i ∈ j ↔ Lex M a b)

def Block (M n x g : ZFSet.{u}) :=
  ∃ k ∈ n, ∃ A ∈ M, SumDomain n x k A ∧
    ∃ F ∈ M, Injects g A F ∧ (∀ a ∈ A, ∃ i ∈ g, pair i a ∈ F) ∧ Increasing M g A F

def Index (M n t x s : ZFSet.{u}) :=
  ∃ g ∈ t, Step g s ∧ Block M n x g

def Window (M n t K x z p : ZFSet.{u}) :=
  x ∈ z ∧ ∃ s ∈ t, Index M n t x s ∧ pair (pair s z) p ∈ K

def windows (M C n t K : ZFSet.{u}) :=
  pairSep (fun a p => split M a fun x z => Window M n t K x z p) (prod t t) C

section
variable {B : Type (u+1)} {ctx : Env M B} {d l m s r' v' : B → ZFSet.{u}} (W : Space M)
include W

def lexTest (ha : Slot ctx d) (hb : Slot ctx l) :
    Test ctx (fun v => Lex M (d v) (l v)) :=
  cmpTest W ha hb (fun _ x y z w => x ∈ z ∨ (x = z ∧ y ∈ w))
    ((Test.mem Slot.new.up.up.up Slot.new.up).or
      ((Test.eq Slot.new.up.up.up Slot.new.up).and (Test.mem Slot.new.up.up Slot.new)))

def domainTest (hn : Slot ctx d) (hx : Slot ctx l) (hk : Slot ctx m) (ha : Slot ctx s) :
    Test ctx (fun v => SumDomain (d v) (l v) (m v) (s v)) :=
  (Test.every W ha ((Test.prod W hx.up hn.up Slot.new).or
    (Test.someIn W hk.up (Test.pairIs W hx.up.up Slot.new Slot.new.up)))).and
    ((Test.every W hx (Test.every W hn.up (Test.edge W Slot.new.up Slot.new ha.up.up))).and
      (Test.every W hk (Test.edge W hx.up Slot.new ha.up)))

def incTest (hg : Slot ctx d) (ha : Slot ctx l) (hf : Slot ctx m) :
    Test ctx (fun v => Increasing M (d v) (l v) (m v)) :=
  Test.every W hg (Test.every W hg.up (Test.every W ha.up.up (Test.every W ha.up.up.up
    ((Test.edge W Slot.new.up.up.up Slot.new.up hf.up.up.up.up).imp
      ((Test.edge W Slot.new.up.up Slot.new hf.up.up.up.up).imp
        ((Test.mem Slot.new.up.up.up Slot.new.up.up).iff (lexTest W Slot.new.up Slot.new)))))))

def blockTest (hn : Slot ctx d) (hx : Slot ctx l) (hg : Slot ctx m) :
    Test ctx (fun v => Block M (d v) (l v) (m v)) :=
  Test.someIn W hn (((domainTest W hn.up.up hx.up.up Slot.new.up Slot.new).and
    ((Test.inj W hg.up.up.up Slot.new.up Slot.new).and
      ((Test.every W Slot.new.up (Test.someIn W hg.up.up.up.up
        (Test.edge W Slot.new Slot.new.up Slot.new.up.up))).and
        (incTest W hg.up.up.up Slot.new.up Slot.new))).ex).ex)

def indexTest (hn : Slot ctx d) (ht : Slot ctx l) (hx : Slot ctx m) (hs : Slot ctx s) :
    Test ctx (fun v => Index M (d v) (l v) (m v) (s v)) :=
  Test.someIn W ht ((Test.Step W Slot.new hs.up).and (blockTest W hn.up hx.up Slot.new))

def windowTest (hn : Slot ctx d) (ht : Slot ctx l) (hk : Slot ctx m)
    (hx : Slot ctx s) (hz : Slot ctx r') (hp : Slot ctx v') :
    Test ctx (fun v => Window M (d v) (l v) (m v) (s v) (r' v) (v' v)) :=
  (Test.mem hx hz).and (Test.someIn W ht
    ((indexTest W hn.up ht.up hx.up Slot.new).and (doubleEdge W Slot.new hz.up hp.up hk.up)))

theorem windows_mem (hc : C ∈ M) (hn : n ∈ M) (ht : t ∈ M) (hk : K ∈ M) :
    windows M C n t K ∈ M := by
  have v := (two ht hk).cons hn
  exact relation W (W.prod ht ht) hc v _
    (splitTest W (ctx := (root M (push n (push t (fun _ => K)))).more.more) Slot.new.up
      (fun z x y => Window M n t K x y z.1)
      (windowTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up
        (parameter v 2).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

theorem window_iff (ht : t ∈ M) (hx : x ∈ t) (hz : z ∈ t) (hp : p ∈ C) :
    pair (pair x z) p ∈ windows M C n t K ↔ Window M n t K x z p :=
  rel_pair.trans ((and_iff_right (pair_mem_prod.mpr ⟨hx,hz⟩)).trans ((and_iff_right hp).trans
    (split_iff.trans ((and_iff_right (W.down ht hx)).trans (and_iff_right (W.down ht hz))))))
end

/-- This is the original trimmed thinning row at index j. -/
def Traced (M n j z p : ZFSet.{u}) :=
  Cof M z n ∧ ReadRows M p (fun _ _ _ g => pair j z ∈ g)

def trimmed (M C n t j : ZFSet.{u}) := pairSep (Traced M n j) t C

theorem trimmed_mem (W : Space M) (hc : C ∈ M) (hn : n ∈ M) (ht : t ∈ M) (hj : j ∈ M) :
    trimmed M C n t j ∈ M := by
  have v := two hn hj
  exact relation W ht hc v _ ((Test.cofinality W Slot.new.up (parameter v 0).up.up).and
    (rowsTest W (c := (root M (push n (fun _ => j))).more.more) Slot.new
      (fun v _ _ _ g => pair j v.2.1 ∈ g)
      (Test.edge W (parameter v 1).up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new)))

theorem trace_iff (ha : a ∈ M) (hf : f ∈ M) (hb : b ∈ M) (hg : g ∈ M) :
    Traced M n j z (pack a f b g) ↔ Cof M z n ∧ pair j z ∈ g := by
  unfold Traced
  rw [rows_iff,and_iff_right ha,and_iff_right hf,and_iff_right hb,and_iff_right hg]

theorem trimmed_name (B : GroundZF M) (P : InternalForcing M) (hn : n ∈ M)
    (ht : t ∈ M) (hj : j ∈ M) :
    ∃ Z : Code P, ReadsTable P (trimmed M P.carrier n t j) Z ∧
    ∀ {G : Set P.Conditions}, Generic P G → ∀ z ∈ t, z ∈ Z.get G ↔
      Cof M z n ∧ ∃ p ∈ G, ReadRows M p.val (fun _ _ _ g => pair j z ∈ g) := by
  obtain ⟨Z,k⟩ := reify P B ht (trimmed_mem (ground_space P B) P.carrier_mem hn ht hj) rel_sub
  refine ⟨Z,k,?_⟩
  intro G hG z hz
  rw [k hG]
  constructor
  · rintro ⟨p,hp,e⟩
    have h := (rel_pair.mp e).2.2
    exact ⟨h.1,p,hp,h.2⟩
  · rintro ⟨h,p,hp,e⟩
    exact ⟨p,hp,rel_pair.mpr ⟨hz,p.property,h,e⟩⟩

end MixedBV.Ground.Relative.Native.Signed
end
