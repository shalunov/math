import BridgeReal824
import J821Sum
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} {k : Γ → N M}

noncomputable def wordIndex (n : N M) (x : M.obj) := Cyl (streamReal M x) n
theorem wordIndexD (i : Num A k) (a : V A x) :
    Num A (fun t => wordIndex (k t) (x t)) := cylD (streamRealD a) i

def wordLength (s : M.obj) (n : N M) :=
  ∀ i : N M, i < n ↔ ∃ z, M.atPair s i.v z

theorem wordLengthD (a : V A x) (i : Num A k) :
    D A (fun t => wordLength (x t) (k t)) := by
  apply D.allN
  let v := Num.norm (V.last A)
  apply D.iff (v.lt i.up)
  apply D.ex
  exact (v.up.v.ord (V.last _)).mem a.up.up

variable {s t : M.obj} {n : N M}
include h
theorem length_map_iff (m : M.Map s n.v M.two) (k : N M) :
    wordLength s k ↔ n = k := by
  have d : wordLength s n :=
    fun i => ⟨fun a => ⟨_,(m.2 _ a).2⟩,fun ⟨_,a⟩ => (h.fmap m a).1⟩
  constructor
  · intro v
    apply N.ext
    apply M.ext
    intro x
    by_cases o : M.mem x M.omega
    · exact (d ⟨x,o⟩).trans (v ⟨x,o⟩).symm
    exact iff_of_false (fun l => o (h.lt_nat n.ok l)) (fun l => o (h.lt_nat k.ok l))
  · rintro rfl
    exact d

theorem agrees_word (a : Real M) (m : M.Map s n.v M.two) :
    Agree a (streamReal M s) n ↔ Word.begins M.toSets (graphOf (bit a)) n.v s := by
  constructor
  · intro p x u
    let i : N M := ⟨x,h.lt_nat n.ok u⟩
    exact (bit_graph_read h a i).trans
      ((congrArg N.v (p i u)).trans (streamReal_map h m i u))
  · intro p i u
    exact N.ext ((bit_graph_read h a i).symm.trans
      ((p i.v u).trans (streamReal_map h m i u).symm))

theorem wordIndex_injective (a : M.Map s n.v M.two) (b : M.Map t n.v M.two)
    (e : wordIndex n s = wordIndex n t) : s = t := by
  have r : InCyl (streamReal M t) (Cyl (streamReal M s) n) := by
    change Cyl _ _ = Cyl _ _ at e
    rw [e]
    exact own _ _
  have p := agreeCyl r
  apply h.graph_ext a b
  intro x u
  let i : N M := ⟨x,h.lt_nat n.ok u⟩
  exact (streamReal_map h a i u).symm.trans
    ((congrArg N.v (p i u)).trans (streamReal_map h b i u))

theorem wordIndex_onto {w : N M} (l : Level n w) :
    ∃ s, M.Map s n.v M.two ∧ wordIndex n s = w := by
  obtain ⟨a,rfl⟩ := l
  obtain ⟨s,m,b⟩ := Game.initial h (bit_graph_real h a) (⟨n.v,n.ok⟩)
  exact ⟨s,m,(cyl_eq ((agrees_word h a m).mpr b)).symm⟩
end Brief824.Degree
