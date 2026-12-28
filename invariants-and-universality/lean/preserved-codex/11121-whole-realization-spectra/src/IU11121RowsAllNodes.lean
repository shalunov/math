import IU11121RowsTreeScale
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem arity_number (sc : Scale V.toSets Φ N) (κ : Measured.Kind) (mk : V.mem k V.omega) :
    V.mem (arity V.toSets κ N k) V.omega := by
  cases κ with
  | random => exact V.laws.infinity.1.2 _ V.laws.infinity.1.1
  | star => exact (sc.2.1.2 _ mk).1

theorem word_height (sc : Scale V.toSets Φ N) (mk : V.mem k V.omega)
    (word : V.Map w (arity V.toSets κ N k) V.two) :
    V.mem w (tower V V.omega 3) := by
  have two := V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  exact map_level (n:=0) word (V.omega_ord.1 _ (arity_number sc κ mk))
    fun _ mi => V.omega_ord.1 _ two _ (word.2 _ mi).1

theorem node_map (sc : Scale V.toSets Φ N) (nd : Node V.toSets κ N s k) :
    V.Map s k (tower V V.omega 3) := by
  obtain ⟨r,m⟩ := nd.2.1
  exact ⟨m.1, fun _ mi => ⟨word_height sc (V.omega_ord.1 _ nd.1 _ mi) (nd.2.2 _ mi),
    (m.2 _ mi).2⟩⟩

theorem node_level (nd : Node V.toSets κ N s k) (nd' : Node V.toSets κ N s i) : k = i := by
  obtain ⟨r,m⟩ := nd.2.1
  obtain ⟨r',m'⟩ := nd'.2.1
  exact V.laws.ext k i fun x => ⟨fun mx => (pair_domain m' (m.2 _ mx).2).1,
    fun mx => (pair_domain m (m'.2 _ mx).2).1⟩

theorem all_nodes (std : StandardApp V) (κ : Measured.Kind) (sc : Scale V.toSets Φ N) :
    ∃ T, ∀ s, V.mem s T ↔ ∃ k, Node V.toSets κ N s k := by
  obtain ⟨T,hT⟩ := V.cut (tower V V.omega 6) (V.env N)
    (fun z => ∃ k, Node V.toSets κ (z 1) (z 0) k) (D.some (codeNode std κ 2 1 0))
  refine ⟨T,fun s => ⟨fun m => ((hT _).mp m).2,?_⟩⟩
  rintro ⟨k,nd⟩
  have m := node_map sc nd
  have sub : V.sub k (tower V V.omega 3) :=
    fun _ mi => tower_mono (n:=0) V.omega_ord.1 (by decide) _ (V.omega_ord.1 _ nd.1 _ mi)
  exact (hT s).mpr ⟨map_level (n:=3) m sub fun _ mi => (m.2 _ mi).1, k,nd⟩

theorem every_word (sc : Scale V.toSets Φ N)
    (allT : ∀ x, V.mem x T ↔ ∃ i, Node V.toSets κ N x i) (nd : Node V.toSets κ N s k) :
    V.Map w (arity V.toSets κ N k) V.two ↔
      ∃ v, Child V.toSets κ N T s k v ∧ V.app v k = w := by
  have top := (V.mem_succ k k).mpr (.inr rfl)
  constructor
  · intro word
    have m := node_map sc nd
    obtain ⟨v,mv,sv,av⟩ := succ_function m (word_height sc nd.1 word)
    have vn : Node V.toSets κ N v (V.succ k) := by
      refine ⟨V.laws.infinity.1.2 _ nd.1,⟨_,mv⟩,?_⟩
      intro i mi
      rcases (V.mem_succ _ _).mp mi with h|rfl
      · have g : V.atPair v i (V.app s i) := sv _ (m.2 _ h).2
        rw [map_at mv g]
        exact nd.2.2 _ h
      rw [map_at mv av]
      exact word
    exact ⟨v,⟨(allT _).mpr ⟨_,vn⟩,vn,sv⟩,map_at mv av⟩
  rintro ⟨v,h,rfl⟩
  exact h.2.1.2.2 _ top


end
end IU11121.Spectra.FreshRows
