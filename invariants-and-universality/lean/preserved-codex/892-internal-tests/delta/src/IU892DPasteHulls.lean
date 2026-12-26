import IU892DPasteCodes

/-! Internal Baire pasting over the cylinder basis. All indices, words,
codes and subsets in this file belong to the same membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Paste
universe u
variable {M : Type u} [L.Structure M]
variable {w c W J A s b y i j k n x : M}

/-- The n-th decoded closed set consists of points whose every prefix
has its bit set at every index for that prefix. -/
def Hull (J W y n c x : M) : Prop :=
  x ∈ₘ c ∧ ∀ k j s, PairAt J k n j → Get W j s → Sub s x → Marked y k

theorem dHull {α : Type*} (J W y n c x : α) :
    D fun e : α → M => Hull (e J) (e W) (e y) (e n) (e c) (e x) := by
  unfold Hull
  apply D.conj; apply D.atom
  apply D.all; apply D.all; apply D.all
  apply D.imp; apply dPairAt; apply D.imp; apply D.Get
  apply D.imp; apply D.sub; apply dMarked

def Row (J W y n c b : M) : Prop := ∀ x, x ∈ₘ b ↔ Hull J W y n c x

theorem dRow {α : Type*} (J W y n c b : α) :
    D fun e : α → M => Row (e J) (e W) (e y) (e n) (e c) (e b) := by
  unfold Row
  apply D.all; apply D.iff; apply D.atom; apply dHull

theorem row_exists (Z : ZF M) (J W y n c : M) : ∃ b, Row J W y n c b := by
  obtain ⟨b,hb⟩ := Z.cut c (fun e =>
    Hull (e (param J)) (e (param W)) (e (param y)) (e (param n)) (e (param c)) (e arg))
    (by apply dHull)
  exact ⟨b,fun x => (hb x).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩

theorem row_closed {d : M} (hW : ListsWords W w) (hb : Row J W y n c b)
    (hd : DiffSet d c b) : OpenIn d c w := by
  refine ⟨fun x hx => ((hd x).mp hx).1, fun x hx => ?_⟩
  obtain ⟨hxc,hxb⟩ := (hd x).mp hx
  have h : ∃ k j s, PairAt J k n j ∧ Get W j s ∧ Sub s x ∧ ¬ Marked y k := by
    by_contra hn
    exact hxb ((hb x).mpr ⟨hxc,fun k j s hp hg hsub =>
      Classical.byContradiction fun hmk => hn ⟨k,j,s,hp,hg,hsub,hmk⟩⟩)
  obtain ⟨k,j,s,hp,hg,hsub,hmk⟩ := h
  refine ⟨s,(hW.2 s).mp ⟨j,hg⟩,hsub,fun t ht hst => (hd t).mpr ⟨ht,fun htb => ?_⟩⟩
  exact hmk (((hb t).mp htb).2 k j s hp hg hst)

def Valid (J W y c w : M) : Prop :=
  ∀ n, n ∈ₘ w → ∃ b, Row J W y n c b ∧ Nowhere b c w

theorem dValid {α : Type*} (J W y c w : α) :
    D fun e : α → M => Valid (e J) (e W) (e y) (e c) (e w) := by
  unfold Valid
  apply D.all; apply D.imp; apply D.atom
  apply D.ex; apply D.conj; apply dRow; apply D.Nowhere

def Inside (J W y c w x : M) : Prop := ∃ n, n ∈ₘ w ∧ Hull J W y n c x

theorem dInside {α : Type*} (J W y c w x : α) :
    D fun e : α → M => Inside (e J) (e W) (e y) (e c) (e w) (e x) := by
  unfold Inside
  apply D.ex; apply D.conj; apply D.atom; apply dHull

/-- Code the closures of the members of a given nowhere dense cover.
A bit records intersection of the original member with a cylinder. -/
theorem real_cover (Z : ZF M) (hc : CantorSpace c w)
    (hW : ListsWords W w) (hJ : ListsPairs J w) (ha : MeagerIn A c w) :
    ∃ y, y ∈ₘ c ∧ Valid J W y c w ∧ ∀ x, x ∈ₘ A → Inside J W y c w x := by
  obtain ⟨hs,F,hF,hn,hcov⟩ := ha
  obtain ⟨y,hy,code⟩ := marked_real Z hc
    (fun e => ∃ n j s b x, PairAt (e (param J)) (e arg) n j ∧ Get (e (param W)) j s ∧
      Get (e (param F)) n b ∧ x ∈ₘ b ∧ Sub s x)
    (by
      apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.ex
      apply D.conj; apply dPairAt; apply D.conj; apply D.Get
      apply D.conj; apply D.Get; apply D.conj; apply D.atom; apply D.sub)
  change ∀ k, k ∈ₘ w → (Marked y k ↔ ∃ n j s b x, PairAt J k n j ∧ Get W j s ∧
    Get F n b ∧ x ∈ₘ b ∧ Sub s x) at code
  refine ⟨y,hy,?_,?_⟩
  · intro n hnw
    obtain ⟨d,hd⟩ := row_exists Z J W y n c
    obtain ⟨b,hb⟩ := hF.2.1 n hnw
    refine ⟨d,hd,fun x hx => ((hd x).mp hx).1,fun s hs' => ?_⟩
    obtain ⟨t,ht,hst,he⟩ := (hn n b hb).2 s hs'
    obtain ⟨j,hj⟩ := (hW.2 t).mpr ht
    obtain ⟨k,hk⟩ := hJ.hit Z hnw (hW.1.domain hj)
    refine ⟨t,ht,hst,fun x hx htx => ?_⟩
    have mark := ((hd x).mp hx).2 k j t hk hj htx
    obtain ⟨p,hp,_⟩ := id hk
    obtain ⟨n',j',t',b',x',hk',hj',hb',hx',htx'⟩ :=
      (code k (hJ.1.domain hp)).mp mark
    obtain ⟨rfl,rfl⟩ := hk.unique hk' hJ
    have et := hW.1.2.2 _ _ _ hj' hj
    have eb := hF.2.2 _ _ _ hb' hb
    subst t'; subst b'
    exact he x' hx' htx'
  · intro x hx
    obtain ⟨n,b,hb,hxb⟩ := hcov x hx
    refine ⟨n,hF.domain hb,hs x hx,fun k j s hk hj hsub => ?_⟩
    obtain ⟨p,hp,_⟩ := id hk
    exact (code k (hJ.1.domain hp)).mpr ⟨n,j,s,b,x,hk,hj,hb,hxb,hsub⟩

#check row_closed
#check real_cover
#print axioms dHull
#print axioms dRow
#print axioms row_exists
#print axioms row_closed
#print axioms dValid
#print axioms dInside
#print axioms real_cover
end IU.SmallTests.Paste
