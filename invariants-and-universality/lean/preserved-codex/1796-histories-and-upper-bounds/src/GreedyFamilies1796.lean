import FiniteDiagram1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {W L U V A r B x : M.obj}

def Block (M : ZFCModel.{0}) (ω W L r U x : M.obj) :=
  ∃ B, M.sub B U ∧ (∃ n, M.mem n ω ∧ M.Equinum B n) ∧
    (∀ a, M.mem a B → M.mem a L ∨ M.atPair r a x) ∧
    ¬∃ y, M.mem y W ∧ M.mem y x ∧ ∀ b, M.mem b B → M.mem y b

/-- Start with the prescribed family L, then consider the other sets
    in an internal well-order. Omitted predecessors need a finite reason. -/
def Initial (M : ZFCModel.{0}) (W L A r U : M.obj) :=
  M.sub L U ∧ M.sub U A ∧ FIP M W U ∧
    ∀ a x, M.mem a U → ¬M.mem a L → M.mem x A → M.atPair r x a →
      M.mem x U ∨ Block M M.omega W L r U x

theorem Block.extend (h : Block M M.omega W L r U x) (s : M.sub U V) :
    Block M M.omega W L r V x := by
  obtain ⟨B,b,p,q,d⟩ := h
  exact ⟨B,fun _ a => s _ (b _ a),p,q,d⟩

theorem Block.excludes (b : Block M M.omega W L r U x) (p : FIP M W U) : ¬M.mem x U := by
  intro hx
  obtain ⟨B,s,t,_,d⟩ := b
  have sub : M.sub (M.adjoin B x) U := fun _ a =>
    ((M.adjoin_iff _ _ _).mp a).elim (s _) (fun e => e.symm ▸ hx)
  obtain ⟨y,hy,q⟩ := p _ sub (finite_insert t)
  exact d ⟨y,hy,q _ ((M.adjoin_iff _ _ _).mpr (.inr rfl)),
    fun _ a => q _ ((M.adjoin_iff _ _ _).mpr (.inl a))⟩

theorem first_difference (w : M.WellOrder A r) (s : M.sub U A) (n : ¬M.sub U V) :
    ∃ x, M.mem x U ∧ ¬M.mem x V ∧ ∀ y, M.mem y U → M.atPair r y x → M.mem y V := by
  obtain ⟨D,d⟩ := M.cut U (M.env V) (fun a => ¬M.mem (a 0) (a 1)) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x U ∧ ¬M.mem x V at d
  have e : ∃ x, M.mem x D := by
    apply Classical.byContradiction
    exact fun p => n (fun x hx => Classical.byContradiction fun h => p ⟨x,(d _).mpr ⟨hx,h⟩⟩)
  obtain ⟨x,h,k⟩ := w.least D (fun _ a => s _ ((d _).mp a).1) e
  exact ⟨x,((d _).mp h).1,((d _).mp h).2,fun y hy q => Classical.byContradiction
    fun a => k _ ((d _).mpr ⟨hy,a⟩) q⟩

theorem Initial.conflict (a : Initial M W L A r U) (b : Initial M W L A r V)
    (tr : ∀ i j k, M.mem i A → M.mem j A → M.mem k A →
      M.atPair r i j → M.atPair r j k → M.atPair r i k)
    {y : M.obj} (hx : M.mem x U) (nx : ¬M.mem x V) (hy : M.mem y V) (ny : ¬M.mem y U)
    (low : ∀ z, M.mem z V → M.atPair r z y → M.mem z U) (lt : M.atPair r x y) : False := by
  obtain ⟨B,s,t,q,d⟩ := (b.2.2.2 _ _ hy (fun h => ny (a.1 _ h)) (a.2.1 _ hx) lt).resolve_left nx
  have sub : M.sub B U := by
    intro z hz
    rcases q _ hz with c|c
    · exact a.1 _ c
    · exact low _ (s _ hz) (tr _ _ _ (b.2.1 _ (s _ hz)) (a.2.1 _ hx) (b.2.1 _ hy) c lt)
  exact Block.excludes (L := L) (r := r) ⟨B,sub,t,q,d⟩ a.2.2.1 hx

theorem Initial.chain (a : Initial M W L A r U) (b : Initial M W L A r V)
    (w : M.WellOrder A r)
    (tr : ∀ i j k, M.mem i A → M.mem j A → M.mem k A →
      M.atPair r i j → M.atPair r j k → M.atPair r i k) :
    M.sub U V ∨ M.sub V U := by
  by_cases h : M.sub U V
  · exact .inl h
  apply Or.inr
  apply Classical.byContradiction
  intro n
  obtain ⟨x,hx,nx,l⟩ := first_difference w a.2.1 h
  obtain ⟨y,hy,ny,k⟩ := first_difference w b.2.1 n
  rcases w.trich _ _ (a.2.1 _ hx) (b.2.1 _ hy) with rfl|lt|lt
  · exact nx hy
  · exact a.conflict b tr hx nx hy ny k lt
  · exact b.conflict a tr hy ny hx nx l lt

end IU1796.History
