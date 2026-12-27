import IU11122Lexicon

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {ρ m : V.obj}
def Roster (V : ZFCModel.{0}) (k s l : V.obj) :=
  (k = V.empty ∧ s = V.empty ∧ l = V.empty) ∨ V.Map l V.omega k

def Links (V : ZFCModel.{0}) (l i a : V.obj) :=
  ∃ row bit n, i = V.ordered row bit ∧ a = V.ordered n bit ∧ V.atPair l n row

def Offsets (V : ZFCModel.{0}) (k s J l ρ : V.obj) :=
  Roster V k s l ∧ V.Map ρ s J ∧
  ∀ i, V.mem i s → ∃ a, V.atPair ρ i a ∧ Links V l i a

theorem dOffsets (V : ZFCModel.{0}) (k s J l ρ : Nat) :
    V.D (fun z => Offsets V (z k) (z s) (z J) (z l) (z ρ)) := by
  unfold Offsets Roster Links
  apply D.both
  · apply D.either
    · repeat' first | apply D.both | apply lifteq | apply tIndex | apply tEmpty
    · exact liftgraph (tIndex V l) (tOmega V) (tIndex V k)
  · apply D.both (D.graph V ρ s J); int16410

theorem offsets_exists (cart : ProdSet V.toSets k V.omega j) (sj : V.sub s j)
    (ls : ListedRows V k s) (jp : V.Product V.omega V.omega J) :
    ∃ l ρ, Offsets V k s J l ρ := by
  by_cases e : k = V.empty
  · obtain rfl := ls.1 e
    exact ⟨V.empty,V.empty,.inl ⟨e,rfl,rfl⟩,⟨fun _ h => (V.laws.empty_spec _ h).elim,
      fun _ h => (V.laws.empty_spec _ h).elim⟩,fun _ h => (V.laws.empty_spec _ h).elim⟩
  obtain ⟨pad,hp⟩ := inhabited_of_ne (V := V) e
  obtain ⟨l,ml,cover,_⟩ := ls.2 pad hp
  obtain ⟨R,hR⟩ := V.relate s J (V.env l) (fun z => Links V (z 2) (z 0) (z 1))
    (by unfold Links; int16410)
  obtain ⟨ρ,mρ,hρ⟩ := select hR (by
    intro i hi
    obtain ⟨row,bit,_,hb,rfl⟩ := (cart _).mp (sj _ hi)
    obtain ⟨n,hn,eq⟩ := cover _ _ hi
    subst row
    exact ⟨_,(jp _).mpr ⟨n,bit,hn,hb,rfl⟩,_,_,_,rfl,rfl,(ml.2 _ hn).2⟩)
  exact ⟨l,ρ,.inr ml,mρ,fun i hi => ⟨_,(mρ.2 i hi).2,hρ i hi⟩⟩

theorem offsets_inj (ofst : Offsets V k s J l ρ) : V.InjOn ρ s := by
  intro i j hi hj eq
  rcases ofst.1 with ⟨_,es,_⟩|ml
  · exact (V.laws.empty_spec _ (es ▸ hi)).elim
  obtain ⟨a,ea,r,b,n,rfl,rfl,er⟩ := ofst.2.2 i hi
  obtain ⟨a,eb,q,t,m,rfl,rfl,eq'⟩ := ofst.2.2 j hj
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V)
    ((map_at ofst.2.1 ea).symm.trans (eq.trans (map_at ofst.2.1 eb)))
  rw [← map_at ml er,← map_at ml eq']

def OnSlots (V : ZFCModel.{0}) (ρ u w : V.obj) :=
  ∀ a, V.mem a w ↔ ∃ i, V.mem i u ∧ V.atPair ρ i a

def Moved (V : ZFCModel.{0}) (ρ u z v : V.obj) :=
  ∀ i, V.mem i u → ∃ a b, V.atPair ρ i a ∧ V.atPair z i b ∧ V.atPair v a b

theorem move_assignment (ofst : Offsets V k s J l ρ) (sub : V.sub u s)
    (slots : OnSlots V ρ u w) (mz : V.Map z u V.two) :
    ∃ v, V.Map v w V.two ∧ Moved V ρ u z v := by
  obtain ⟨R,hR⟩ := V.relate w V.two (push ρ (push u (V.env z))) (fun x =>
    ∃ i, V.mem i (x 3) ∧ V.atPair (x 2) i (x 0) ∧ V.atPair (x 4) i (x 1)) (by int16410)
  obtain ⟨v,mv,hv⟩ := select hR (by
    intro a ha
    obtain ⟨i,hi,ea⟩ := (slots _).mp ha
    exact ⟨_,(mz.2 _ hi).1,i,hi,ea,(mz.2 _ hi).2⟩)
  refine ⟨v,mv,?_⟩
  intro i hi
  have ea := (ofst.2.1.2 _ (sub _ hi)).2
  have ma := (slots _).mpr ⟨i,hi,ea⟩
  obtain ⟨j,hj,ej,ez⟩ := hv _ ma
  have eq := offsets_inj ofst j i (sub _ hj) (sub _ hi) (map_at ofst.2.1 ej)
  subst j
  exact ⟨_,_,ea,ez,(mv.2 _ ma).2⟩

end
end IU11122
