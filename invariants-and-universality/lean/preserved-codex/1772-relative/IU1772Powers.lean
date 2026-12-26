import IU1772Subsets
/-! Internal powers by a ground set of hereditary subnames. The power name and every definable restriction are constructed before choosing a generic filter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


def Pow (N X Y : ZFSet.{u}) := Y ∈ N ∧ ∀ z, z ∈ Y ↔ z ∈ N ∧ z ⊆ X

def Params (N : ZFSet.{u}) (v : Nat → ZFSet.{u}) := ∀ i, v i ∈ N

structure Space (N : ZFSet.{u}) : Prop where
  down : ∀ {x y : ZFSet.{u}}, y ∈ N → x ∈ y → x ∈ N
  double : ∀ {x y : ZFSet.{u}}, x ∈ N → y ∈ N → ({x,y} : ZFSet.{u}) ∈ N
  union : ∀ {x y : ZFSet.{u}}, x ∈ N → y ∈ N → x ∪ y ∈ N
  power : ∀ {x : ZFSet.{u}}, x ∈ N → ∃ y, Pow N x y
  sep : ∀ {x : ZFSet.{u}}, x ∈ N → ∀ {v}, Params N v → ∀ a : Sentence,
    ∃ y ∈ N, ∀ z, z ∈ y ↔ z ∈ x ∧ Holds N (push z v) a

theorem def_holds {A : Type (u+1)} {V : (A → ZFSet.{u}) → Prop} {v : A → Nat → ZFSet.{u}}
    (a : Sentence) (hv : ∀ i, V (fun w => v w i)) :
    Defin M V (fun w => Holds M (v w) a) := by
  induction a generalizing A with
  | eq i j => exact .eq (hv i) (hv j)
  | mem i j => exact .mem (hv i) (hv j)
  | conj a b ha hb => exact .conj (ha hv) (hb hv)
  | neg a ha => exact .neg (ha hv)
  | ex a ha => exact .ex (ha (V := More V) (v := fun w => push w.1 (v w.2))
      (by rintro (_|i); exact .new; exact .old (hv i)))

variable (B : GroundZF M)
include P B in
theorem ground_space : Space M := by
  have base := B.basic.checkFragment P
  refine ⟨fun {_ _} => P.down,fun {_ _} h k => base.upair h k,fun {_ _} h k => base.union h k,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,h⟩ := (B.basic.base P).power _ hx
    refine ⟨y,hy,fun z => ⟨fun hz => ⟨P.down hy hz,fun t ht =>
      (h z (P.down hy hz)).mp hz t (P.down (P.down hy hz) ht) ht⟩,
      fun hz => (h z hz.1).mpr (fun _ _ ht => hz.2 ht)⟩⟩
  · intro x hx v hv a
    exact cut P B hx (def_holds (v := fun z => push z v) a
      (by rintro (_|i); exact Param.arg; exact Param.const (hv i)))

variable {P} {G : Set P.Conditions} {X : ZFSet.{u}}
include B in
theorem power_name (hx : X ∈ M) (hn : HereditaryName P X) :
    ∃ A ∈ M, HereditaryName P A ∧
      ∀ {G : Set P.Conditions}, Generic P G → Pow (extension P G) (val P G X) (val P G A) := by
  obtain ⟨R,h⟩ := pool P B hx
  obtain ⟨D,hD,hd⟩ := (ground_space P B).power h.1
  have base := B.basic.checkFragment P
  have hm := base.prod hD P.carrier_mem
  have na : HereditaryName P (prod D P.carrier) := by
    apply (hereditaryName_iff P _).mpr
    intro e he
    obtain ⟨U,hu,p,hp,rfl⟩ := mem_prod.mp he
    exact ⟨U,⟨p,hp⟩,rfl,h.hered hn ((hd U).mp hu).2⟩
  refine ⟨_,hm,na,fun {G} hG => ⟨(mem_extension P G _).mpr ⟨_,hm,na,rfl⟩,?_⟩⟩
  intro z
  constructor
  · intro hz
    obtain ⟨U,p,he,_,rfl⟩ := (mem_val P G _ _).mp hz
    obtain ⟨hu,sub⟩ := (hd _).mp (pair_mem_prod.mp he).1
    exact ⟨(mem_extension P G _).mpr ⟨U,hu,h.hered hn sub,rfl⟩,h.subset hG sub⟩
  · rintro ⟨hz,sub⟩
    obtain ⟨σ,hσ,nσ,rfl⟩ := (mem_extension P G _).mp hz
    obtain ⟨U,hU,le,_,hu⟩ := separate_name B h hn (w := fun _ => σ)
      (fun _ => ⟨hσ,nσ⟩) (.mem 0 1)
    have eq : val P G σ = val P G U := by
      apply ZFSet.ext
      intro t
      rw [hu hG]
      exact ⟨fun ht => ⟨sub ht,ht⟩,fun ht => ht.2⟩
    obtain ⟨p,hp⟩ := hG.nonempty
    exact (mem_val P G _ _).mpr ⟨U,p,pair_mem_prod.mpr
      ⟨(hd _).mpr ⟨hU,le⟩,p.property⟩,hp,eq⟩

theorem union_name {X Y : ZFSet.{u}} (nx : HereditaryName P X) (ny : HereditaryName P Y) :
    HereditaryName P (X ∪ Y) ∧ val P G (X ∪ Y) = val P G X ∪ val P G Y := by
  constructor
  · rw [hereditaryName_iff] at nx ny ⊢
    intro e he
    exact (mem_union.mp he).elim (nx e) (ny e)
  · apply ZFSet.ext
    intro z
    rw [mem_union,mem_val,mem_val,mem_val]
    constructor
    · rintro ⟨x,p,he,hp,e⟩
      exact (mem_union.mp he).imp (fun h => ⟨x,p,h,hp,e⟩) (fun h => ⟨x,p,h,hp,e⟩)
    · rintro (⟨x,p,he,hp,e⟩|⟨x,p,he,hp,e⟩)
      · exact ⟨x,p,mem_union.mpr (.inl he),hp,e⟩
      · exact ⟨x,p,mem_union.mpr (.inr he),hp,e⟩

include B in
theorem generic_space (hG : Generic P G) : Space (extension P G) := by
  have base := B.basic.checkFragment P
  refine ⟨fun {_ _} => extension_transitive P G,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨a,ha,na,rfl⟩ := (mem_extension P G _).mp hx
    obtain ⟨b,hb,nb,rfl⟩ := (mem_extension P G _).mp hy
    refine (mem_extension P G _).mpr ⟨_,base.prod (base.upair ha hb) P.carrier_mem,?_,?_⟩
    · apply (hereditaryName_iff P _).mpr
      intro e he
      obtain ⟨U,hu,p,hp,rfl⟩ := mem_prod.mp he
      refine ⟨U,⟨p,hp⟩,rfl,?_⟩
      rcases mem_pair.mp hu with rfl|rfl
      · exact na
      · exact nb
    · apply ZFSet.ext
      intro z
      rw [mem_pair,mem_val]
      obtain ⟨p,hp⟩ := hG.nonempty
      constructor
      · rintro (rfl|rfl)
        · exact ⟨a,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl),p.property⟩,hp,rfl⟩
        · exact ⟨b,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inr rfl),p.property⟩,hp,rfl⟩
      · rintro ⟨U,q,he,_,rfl⟩
        exact (mem_pair.mp (pair_mem_prod.mp he).1).imp (congrArg (val P G)) (congrArg (val P G))
  · intro x y hx hy
    obtain ⟨a,ha,na,rfl⟩ := (mem_extension P G _).mp hx
    obtain ⟨b,hb,nb,rfl⟩ := (mem_extension P G _).mp hy
    obtain ⟨nu,e⟩ := union_name (G := G) na nb
    exact (mem_extension P G _).mpr ⟨_,base.union ha hb,nu,e.symm⟩
  · intro x hx
    obtain ⟨a,ha,na,rfl⟩ := (mem_extension P G _).mp hx
    obtain ⟨U,_,_,hu⟩ := power_name B ha na
    exact ⟨_,hu hG⟩
  · intro x hx v hv a
    obtain ⟨X,hX,hn,rfl⟩ := (mem_extension P G _).mp hx
    obtain ⟨R,hR⟩ := pool P B hX
    choose w hw nw e using fun i => (mem_extension P G _).mp (hv i)
    obtain ⟨U,hU,_,nu,hu⟩ := separate_name B hR hn (w := w) (fun i => ⟨hw i,nw i⟩) a
    rw [funext e]
    exact ⟨_,(mem_extension P G _).mpr ⟨_,hU,nu,rfl⟩,hu hG⟩

end MixedBV.Ground.Relative
end
