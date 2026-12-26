import IU1083Schemas

/-!
Pairing, unions, power sets and choice by genuine names. The ground
operations below consist of two fixed constructions on sets. Neither
one mentions any valuation. The conditional preservation proof uses
no closure hypothesis at all on the extension.
-/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

namespace FO
open Filter

def unionName (C O τ : Z) : Z :=
  pairSep (fun u p => ∃ v ∈ children τ, ∃ q ∈ C, ∃ r ∈ C, pair v q ∈ τ ∧
    pair u r ∈ v ∧ pair p q ∈ O ∧ pair p r ∈ O) (children (sUnion (children τ))) C

def up (C x y : Z) := prod ({x,y} : Z) C
def pn (C x y : Z) := up C (up C x x) (up C x y)
def codedPairs (C X a J F : Z) : Z :=
  ZFSet.range fun r : {s : ↥X × ↥a × ↥(children F) //
    pair s.1.val s.2.1.val ∈ J ∧ pair s.2.1.val s.2.2.val ∈ F} =>
      pn C r.val.1.val r.val.2.2.val

structure Operations (B : Base M) : Prop extends Cleanup B where
  flatten : ∀ C ∈ M, ∀ O ∈ M, ∀ τ ∈ M, unionName C O τ ∈ M
  pairs : ∀ C ∈ M, ∀ X ∈ M, ∀ a ∈ M, ∀ J ∈ M, ∀ F ∈ M, codedPairs C X a J F ∈ M

variable (B : Base M) {G : Set B.P.Conditions} (hg : Generic B.P G)

include hg in
theorem union_val (τ : Z) :
    val B.P G (unionName words order τ) = sUnion (val B.P G τ) := by
  apply ZFSet.ext
  intro z
  rw [mem_val,mem_sUnion]
  constructor
  · rintro ⟨u,p,h,hp,rfl⟩
    obtain ⟨_,_,_,_,e,v,_,q,hq,r,hr,t,k,w,l⟩ := mem_pairSep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨_,(mem_val ..).mpr ⟨v,⟨q,hq⟩,t,hg.upward hp w,rfl⟩,
      (mem_val ..).mpr ⟨u,⟨r,hr⟩,k,hg.upward hp l,rfl⟩⟩
  · rintro ⟨y,h,k⟩
    obtain ⟨v,q,t,hq,rfl⟩ := (mem_val ..).mp h
    obtain ⟨u,r,e,hr,rfl⟩ := (mem_val ..).mp k
    obtain ⟨p,hp,w,l⟩ := hg.directed hq hr
    have m : pair u r.val ∈ sUnion (children τ) := mem_sUnion.mpr ⟨_,child_bound t,e⟩
    exact ⟨u,p,mem_pairSep.mpr ⟨_,child_bound m,_,p.property,rfl,v,child_bound t,_,q.property,
      _,r.property,t,e,w,l⟩,hp,rfl⟩

include hg in
theorem all_values (X z : Z) :
    z ∈ val B.P G (prod X words) ↔ ∃ a ∈ X, z = val B.P G a := by
  rw [mem_val]
  constructor
  · rintro ⟨a,p,h,_,e⟩
    exact ⟨_,(pair_mem_prod.mp h).1,e⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨p,hp⟩ := hg.nonempty
    exact ⟨a,p,pair_mem_prod.mpr ⟨h,p.property⟩,hp,rfl⟩

include hg in
theorem up_val (x y : Z) :
    val B.P G (up words x y) = ({val B.P G x,val B.P G y} : Z) := by
  apply ZFSet.ext
  intro z
  rw [up,all_values B hg,mem_pair]
  constructor
  · rintro ⟨a,h,rfl⟩
    rcases mem_pair.mp h with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨x,mem_pair.mpr (.inl rfl),rfl⟩
    · exact ⟨y,mem_pair.mpr (.inr rfl),rfl⟩

include hg in
theorem pn_val (x y : Z) : val B.P G (pn words x y) = pair (val B.P G x) (val B.P G y) := by
  rw [pn,up_val B hg,up_val B hg,up_val B hg,pair_eq_singleton]
  rfl

def isSub : Form 2 := .neg (.ex (.conj (.mem 0 1) (.neg (.mem 0 2))))

theorem sub_sat {U x : Z} (ht : U.IsTransitive) (hx : x ∈ U) (a : Z) :
    sat U isSub (Fin.cons x (fun _ => a)) ↔ x ⊆ a := by
  simp only [isSub,sat]
  change (¬∃ z ∈ U, z ∈ x ∧ z ∉ a) ↔ _
  exact ⟨fun h z hz => by_contra fun k => h ⟨z,ht.mem_trans hz hx,hz,k⟩,
    fun h ⟨_,_,hz,k⟩ => k (h hz)⟩

def seeds (M : Z) := Basic M ∧ Need isSub M ∧ Cut isSub M ∧ Cut (.mem 0 1 : Form 2) M

theorem seeds_ok : ∀ᶠ M in finiteZFC, Base M → seeds M := by
  filter_upwards [basic,need isSub,cut_mem isSub,cut_mem (.mem 0 1 : Form 2)] with M h k t v B
  exact ⟨h,k B,t B,v B⟩

variable (S : seeds M) (O : Operations B)
include S O hg

theorem pow {x : Z} (hx : x ∈ extension B.P G) :
    ∃ y ∈ extension B.P G, ∀ z ∈ extension B.P G, z ∈ y ↔ z ⊆ x := by
  obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension ..).mp hx
  have L := (B.model.checkFragment B.P).toGroundBase
  obtain ⟨Y,hY,ky⟩ := S.1.power _ (L.prod (child_mem hτ L) B.nodes_in)
  have U := val_mem B O.toCleanup G (L.prod hY B.nodes_in)
  have ht : (extension B.P G).IsTransitive := fun _ hy _ hz =>
    extension_transitive B.P G hy hz
  refine ⟨_,separation B O.toCleanup hg isSub S.2.1 S.2.2.1 (fun _ => _) (fun _ => hx) _ U,?_⟩
  intro z hz
  rw [mem_sep,sub_sat ht hz]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨ρ,hρ,_,rfl⟩ := (mem_extension ..).mp hz
  let f : Env 1 := fun _ => ρ
  have hf : In M f := fun _ => hρ
  let φ : Form 2 := .mem 0 1
  have eq := cut_exact B O.toCleanup hg hτ φ (by simp [φ,Need]) hf
  apply (all_values B hg Y _).mpr
  refine ⟨_,(ky _ (S.2.2.2 _ hτ _ hf)).mpr sep_subset,?_⟩
  rw [eq]
  apply ZFSet.ext
  intro t
  rw [mem_sep]
  change t ∈ val B.P G ρ ↔ t ∈ val B.P G τ ∧ t ∈ val B.P G ρ
  exact ⟨fun k => ⟨h k,k⟩,fun k => k.2⟩

theorem choice {x : Z} (hx : x ∈ extension B.P G) :
    ∃ a ∈ extension B.P G, a.IsOrdinal ∧ ∃ f ∈ extension B.P G, Covers x a f := by
  obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension ..).mp hx
  have chk := B.model.checkFragment B.P
  have L := chk.toGroundBase
  have sub := ground_subset_extension B.P chk hg
  have hX := child_mem hτ L
  obtain ⟨a,ha,ord,J,hJ,h⟩ := S.1.choice _ hX
  obtain ⟨F,hF,hc⟩ := checkGraph B.P chk ha
  let Y := codedPairs words (children τ) a J F
  have hY : Y ∈ M := O.pairs _ B.nodes_in _ hX _ ha _ hJ _ hF
  have corr := CheckFormula.correct B.P L hc.1
  have k (z i : Z) : pair z i ∈ val B.P G (prod Y words) ↔
      ∃ u ∈ children τ, i ∈ a ∧ pair u i ∈ J ∧ z = val B.P G u := by
    rw [all_values B hg]
    constructor
    · rintro ⟨v,hv,he⟩
      obtain ⟨⟨⟨u,j,w⟩,hu,hw⟩,rfl⟩ := mem_range.mp hv
      change pair z i = val B.P G (pn words u.val w.val) at he
      rw [pn_val B hg,(CheckFormula.entry B.P corr hw).1,val_check B.P hg] at he
      obtain ⟨rfl,rfl⟩ := pair_inj.mp he
      exact ⟨_,u.property,j.property,hu,rfl⟩
    · rintro ⟨u,hu,hi,e,rfl⟩
      have hw := (CheckFormula.entry B.P corr (CheckFormula.canonical B.P L hc)).2.2 i hi
      have hh : checkName B.P i ∈ children F := mem_sUnion.mpr ⟨({i,checkName B.P i} : Z),
        mem_sUnion.mpr ⟨_,hw,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩
      exact ⟨pn words u (checkName B.P i),mem_range.mpr
        ⟨⟨(⟨u,hu⟩,⟨i,hi⟩,⟨_,hh⟩),e,hw⟩,rfl⟩,
        by rw [pn_val B hg,val_check B.P hg]⟩
  refine ⟨a,sub ha,ord,_,val_mem B O.toCleanup G (L.prod hY B.nodes_in),?_,?_⟩
  · intro z hz
    obtain ⟨u,p,hu,_,rfl⟩ := (mem_val ..).mp hz
    obtain ⟨i,hi,e⟩ := h.onto _ (child_bound hu)
    exact ⟨i,hi,(k _ _).mpr ⟨u,child_bound hu,hi,e,rfl⟩⟩
  · intro x _ y _ i hi hx hy
    obtain ⟨u,hu,_,t,rfl⟩ := (k _ _).mp hx
    obtain ⟨v,hv,_,r,rfl⟩ := (k _ _).mp hy
    rw [h.single u hu v hv i hi t r]

theorem basic_extension : Basic (extension B.P G) where
  trans := fun _ hy _ hx => extension_transitive B.P G hy hx
  infinity := ground_subset_extension B.P (B.model.checkFragment B.P) hg S.1.infinity
  pairing := by
    intro x hx y hy
    obtain ⟨u,hu,_,rfl⟩ := (mem_extension ..).mp hx
    obtain ⟨v,hv,_,rfl⟩ := (mem_extension ..).mp hy
    rw [← up_val B hg]
    exact val_mem B O.toCleanup G ((B.model.checkFragment B.P).prod (S.1.pairing _ hu _ hv) B.nodes_in)
  union := by
    intro x hx
    obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension ..).mp hx
    rw [← union_val B hg]
    exact val_mem B O.toCleanup G (O.flatten _ B.nodes_in _ B.order_in _ hτ)
  power := fun _ hx => pow B hg S O hx
  choice := fun _ hx => choice B hg S O hx
omit S O hg

def Stable (P : Z → Prop) (M : Z) : Prop :=
  ∀ B : Base M, Operations B → ∀ G, Generic B.P G → P (extension B.P G)

theorem stable_instance (s : Instance) : ∀ᶠ M in finiteZFC, Stable (fun X => holds X s) M := by
  cases s with
  | sep φ =>
    filter_upwards [need φ,cut_mem φ] with M h k B O G g
    exact separation B O.toCleanup g φ (h B) (k B)
  | coll φ =>
    filter_upwards [need φ,bound φ] with M h k B O G g
    exact collection B O.toCleanup g φ (h B) (k B)

/-- For any requested finite extension fragment, a single finite ground
fragment works for every Cohen generic over every eligible ground. -/
theorem survive {P : Z → Prop} (h : ∀ᶠ M in finiteZFC, P M) :
    ∀ᶠ M in finiteZFC, Stable P M := by
  obtain ⟨L,k⟩ := finite_iff.mp h
  filter_upwards [seeds_ok,gather L stable_instance] with M hM t B O G g
  exact k _ ⟨basic_extension B g (hM B) O,fun s hs => t _ hs B O G g⟩

include O hg in
theorem full (H : FullZFC M) : FullZFC (extension B.P G) := by
  have a := basic_extension B hg (full_use H seeds_ok B) O
  exact ⟨a.trans,a.infinity,a.pairing,a.union,a.power,a.choice,
    fun φ => full_use H (stable_instance (.sep φ)) B O G hg,
    fun φ => full_use H (stable_instance (.coll φ)) B O G hg⟩

end FO
end IU1083
