import FourReals1634
import PositiveReceiver1634

/-! Application at the final algebra itself. No ccc or size estimate
on the composite order is needed. The only test input is binary. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal EastonBV IU1631 IU1632 IU1634.Borel IU.Model1636
variable {B : Type} [CompleteBooleanAlgebra B]

def lawful (p : B) (F : Borel.Decoder B) : Prop :=
  ∀ (x y u v : RealName B) (b : B), b ≤ p → b ≤ equal x u → b ≤ equal y v →
    b ≤ equal (F x y) (F u v)

theorem lawful_iff (p : B) (F : Borel.Decoder B) : lawful p F ↔ p ≤ respects F := by
  constructor
  · intro h
    exact le_iInf fun x => le_iInf fun u => le_iInf fun y => le_iInf fun v =>
      le_himp_iff.mpr (h x y u v _ inf_le_left (inf_le_right.trans inf_le_left)
        (inf_le_right.trans inf_le_right))
  · intro h x y u v b hb hx hy
    exact (le_inf hb (le_inf hx hy)).trans (le_himp_iff.mp
      ((((h.trans (iInf_le _ x)).trans (iInf_le _ u)).trans (iInf_le _ y)).trans (iInf_le _ v)))

def unary (f : RealName B → RealName B) : Prop :=
  ∀ x y, equal x y ≤ equal (f x) (f y)

/-- The two unary functions are actual functions of real names.
They are globally extensional even for targets defined on a piece. -/
def strongSquare (F : Borel.Decoder B) : Prop :=
  lawful ⊤ F ∧ ∀ (A : Borel.Decoder B) (p : B), lawful p A →
    ∃ f g : RealName B → RealName B, unary f ∧ unary g ∧
      ∀ x y, p ≤ equal (F (f x) (g y)) (A x y)

theorem square_truth {F : Borel.Decoder B} (h : strongSquare F) : realUniversal F = ⊤ := by
  refine top_unique (le_inf ((lawful_iff _ _).mp h.1)
    (le_iInf fun A => le_himp_iff.mpr ?_))
  rw [top_inf_eq]
  obtain ⟨f,g,hf,hg,hfg⟩ := h.2 A (respects A) ((lawful_iff _ _).mpr le_rfl)
  have hu {l : RealName B → RealName B} (hl : unary l) : respects A ≤ unaryRespects l :=
    le_iInf fun x => le_iInf fun y => le_himp_iff.mpr (inf_le_right.trans (hl x y))
  exact le_iSup_of_le f (le_iSup_of_le g (le_inf (le_inf (hu hf) (hu hg))
    (le_iInf fun x => le_iInf (hfg x))))

theorem square_from_binary [Nontrivial B] (hc : Power B ℵ₀ lam) {W : Name B}
    (hfs : IU1633.Names.NamedFSigma (Fin 2) W)
    (hu : IU1633.Names.universalTruth (X := fun _ => Labels) axis W = ⊤) :
    namedBits (realizedDecoder W) ∧ strongSquare (realizedDecoder W) := by
  have bits := realizedBits (named_bits hfs)
  have hD := (lawful_iff _ _).mpr (namedBits_respects _ bits).ge
  refine ⟨bits,hD,?_⟩
  intro A p hA
  obtain ⟨r,q,hq⟩ := power_enumerates uncountable_lam.le hc
  choose Q hQ using fun x => selected r x (q x) (hq x)
  have ht := (IU1633.Names.truth_iff (X := fun _ => Labels) axis W).mpr hu
  obtain ⟨l,hl⟩ := IU1633.readRows_universal ht (fun z => A (r (z 0)) (r (z 1)))
  let S (i : Fin 2) (t : Fin 1 → Labels) := l i (t 0)
  let f (i : Fin 2) (x : RealName B) := read r (S i) (fun _ => x)
  have hf (i : Fin 2) : unary (f i) :=
    fun x y => read_local r (S i) (fun _ => x) (fun _ => y) _ le_top (fun _ => le_rfl)
  have active (i : Fin 2) (x : RealName B) (a : Labels) :
      (Q x).piece a ≤ equal (f i x) (l i a) :=
    read_at r (S i) (fun _ => x) (fun _ => a) (fun _ => (hQ x a).le)
  have decode (a b : Labels) : realizedDecoder W (l 0 a) (l 1 b) = A (r a) (r b) := by
    have e : (fun i => l i (axis i ![a,b])) = ![l 0 a,l 1 b] := by
      funext i
      fin_cases i <;> rfl
    have hh := hl ![a,b]
    rw [e] at hh
    exact hh.symm
  refine ⟨f 0,f 1,hf 0,hf 1,fun x y => ?_⟩
  refine finitePieces (n := 2) ![Q x,Q y] fun z b hb hz => ?_
  have hx : b ≤ (Q x).piece (z 0) := hz 0
  have hy : b ≤ (Q y).piece (z 1) := hz 1
  have he := hD _ _ _ _ b le_top (hx.trans (active 0 x _)) (hy.trans (active 1 y _))
  rw [decode] at he
  exact eq_trans he (eq_rev (hA _ _ _ _ b hb
    ((hx.trans_eq (hQ x _)).trans inf_le_left) ((hy.trans_eq (hQ y _)).trans inf_le_left)))

end IU1634.FaceRead
