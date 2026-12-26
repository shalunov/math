import IU622Union
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

namespace Data
variable {u : Mode} (L : Data M u)

/-- Four literal well-ordered unions in the model, simultaneously for all
finite m. The last sections at the bottom are internally countable. No
external well-foundedness or standardness of the model is assumed. -/
theorem wellordered_aggregation (Z : ZF M) :
    ∃ G T A N H,
      (∀ m i n a t x y, M.atPair G (entry M m i n a t) (M.ordered x y) ↔
        Test M u L.E L.C L.D L.F L.δ L.κ M.omega m i n a t x y) ∧
      (∀ m x y, M.atPair H m (M.ordered x y) ↔ AnyBad M u L.E L.C L.D L.F L.δ L.κ m x y) ∧
      ∀ m, M.mem m M.omega →
        UnionStep M N H m L.δ L.points ∧
        ∀ i, M.mem i L.δ →
          UnionStep M A N (M.ordered m i) M.omega L.points ∧
          ∀ n, M.mem n M.omega → ∃ S U,
            (∀ a, M.mem a S ↔ M.Map a n L.κ) ∧
            (∀ t, M.mem t U ↔ M.Map t n m ∧ M.Onto t n m) ∧
            UnionStep M T A (M.ordered (M.ordered m i) n) S L.points ∧
            ∀ a, M.mem a S →
              UnionStep M G T (M.ordered (M.ordered (M.ordered m i) n) a) U L.points ∧
              ∀ t x, M.mem t U → M.Map x m L.C →
                ∃ B, M.AtMost B M.omega ∧
                  ∀ y, M.mem y B ↔ M.atPair G (entry M m i n a t) (M.ordered x y) := by
  obtain ⟨G,T,A,N,H,hG,hT,hA,hN,hH,eq,idx⟩ := L.aggregate Z
  obtain ⟨_,ordI,_⟩ := ordinal_order Z L.index
  obtain ⟨_,ordN,_⟩ := ordinal_order Z (omega_ordinal Z)
  have supp : ∀ m i n a t q, M.atPair G (entry M m i n a t) q →
      M.mem i L.δ ∧ M.mem n M.omega ∧ M.Map a n L.κ ∧
      (M.Map t n m ∧ M.Onto t n m) ∧ M.mem q L.points := by
    intro m i n a t q e
    obtain ⟨m',i',n',a',t',x,y,r,rfl,test⟩ := (hG _ _).mp e
    obtain ⟨r₁,rfl⟩ := ord_inj Z r
    obtain ⟨r₂,rfl⟩ := ord_inj Z r₁
    obtain ⟨r₃,rfl⟩ := ord_inj Z r₂
    obtain ⟨rfl,rfl⟩ := ord_inj Z r₃
    obtain ⟨hm,hi,hn,ha,ht,o,hx,hy,_⟩ := test
    exact ⟨hi,hn,ha,⟨ht,o⟩,box_mem Z (map_bound Z hx (nat_sub Z _ hm)) hy⟩
  refine ⟨G,T,A,N,H,fun _ _ _ _ _ _ _ => (hG _ _).trans (decode Z),eq,?_⟩
  intro m hm
  constructor
  · apply union_step Z hH ordI
    intro i q h
    obtain ⟨n,k⟩ := (hN _ _).mp h
    obtain ⟨a,l⟩ := (hA _ _).mp k
    obtain ⟨t,e⟩ := (hT _ _).mp l
    have p := supp m i n a t q e
    exact ⟨p.1,p.2.2.2.2⟩
  intro i hi
  constructor
  · apply union_step Z hN ordN
    intro n q h
    obtain ⟨a,l⟩ := (hA _ _).mp h
    obtain ⟨t,e⟩ := (hT _ _).mp l
    have p := supp m i n a t q e
    exact ⟨p.2.1,p.2.2.2.2⟩
  intro n hn
  obtain ⟨S,_,U,_,ws,wu,hs,hu,c⟩ := idx m n hm hn
  refine ⟨S,U,hs,hu,?_,?_⟩
  · apply union_step Z hA ws
    intro a q h
    obtain ⟨t,e⟩ := (hT _ _).mp h
    have p := supp m i n a t q e
    exact ⟨(hs _).mpr p.2.2.1,p.2.2.2.2⟩
  · intro a ha
    refine ⟨?_,fun t x ht hx => c i a t x hi ha ht hx⟩
    apply union_step Z hT wu
    intro t q h
    have p := supp m i n a t q h
    exact ⟨(hu _).mpr p.2.2.2.1,p.2.2.2.2⟩

end Data
end IU622
