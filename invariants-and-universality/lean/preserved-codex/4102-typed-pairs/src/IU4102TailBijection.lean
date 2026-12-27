import IU4102TailTransport
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}

/-- Pairwise transport on the actual raw carrier. Every representative
having the source prefix lands on the designated target prefix, and
every representative with the latter prefix has such a preimage. -/
theorem FixedDiagram.tailBijection (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zz : void z) (tr : ∀ l n r, rel L l n r → TripleRank w a z r)
    (ua : u ∈ a) (dj : val B D J) (dj' : val B D' J')
    (s : SimplePrefix E J u) (t : SimplePrefix E J' u) (same : meet R u D D') :
    ∃ U T r, CoherentPrefix w a L W u U D D' ∧
      (∀ i k l, rel U i k l ↔ i ∈ u ∧ SameNode E J J' i k l) ∧
      TreeAction w a L W T ∧ BankBelow U T u ∧
      (∀ i k l d, i ∉ u → rel T i k l → FreeSlot a L W i k d → FreeSlot a L W i l d) ∧
      graph r (el X) (el X) ∧ inj r ∧ onto r (el X) ∧
      (∀ x y, val r x y ↔ x ∈ X ∧ MovedDiagram w a L W T x y) ∧
      ∀ x y, val r x y → meet R a x y ∧ (RawBelow D x u ↔ RawBelow D' y u) := by
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,dj'⟩
  have ou := ordMember ha ua
  have subu := ha.1 u ua
  obtain ⟨U,pre,read⟩ := dgm.compatible H data zz tr ou subu s t same
  obtain ⟨T,per,below,digits⟩ := pre.extend H dgm.trees ou subu
  obtain ⟨r,gr,ir,sr,rr,agree⟩ := data.reindex H hw ha lad tw per
  have act {x y : V} (xy : val r x y) : DiagramMove w a L W T x y :=
    ⟨per,(data.raw x).mp (typed gr xy).1,(data.raw y).mp (typed gr xy).2,((rr x y).mp xy).2⟩
  have take {x y : V} (xy : val r x y) : RawBelow D x u → RawBelow D' y u :=
    pre.transport H dgm.trees ou subu per below dgm.lraw dgm.swap.lraw (act xy)
  refine ⟨U,T,r,pre,read,per,below,digits,gr,ir,sr,rr,?_⟩
  intro x y xy
  refine ⟨agree x y xy,take xy,?_⟩
  intro by'
  obtain ⟨b,db⟩ := total gr (typed data.family dj).1
  have sb := take db (fun _ _ _ => Iff.rfl)
  exact (act db).reflected H dgm.trees ua (act xy) fun i iu f =>
    (sb i iu f).symm.trans (by' i iu f)


end IU4102.Native
