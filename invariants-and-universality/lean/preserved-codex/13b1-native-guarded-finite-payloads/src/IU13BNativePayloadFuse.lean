import IU13BNativePayload

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {I X b : M.obj}

/-- Fuse actual model-coded visible prefix graphs. Coverage and
    compatibility must hold on the original internally indexed
    history, not just on externally standard stages. -/
theorem native_fuse_payload_graph
    (cover : ∀ i, M.mem i I → ∃ n s y, M.mem n M.omega ∧
      M.atPair b n s ∧ M.atPair s i y ∧ M.mem y X)
    (agree : ∀ n m s t i x y,
      M.mem n M.omega → M.mem m M.omega →
      M.atPair b n s → M.atPair b m t → M.mem i I →
      M.atPair s i x → M.atPair t i y → x = y) :
    ∃ f, M.Map f I X ∧
      ∀ n s i y, M.mem n M.omega → M.atPair b n s →
        M.mem i I → M.atPair s i y → M.atPair f i y := by
  obtain ⟨R,hR⟩ := M.relate I X (push b (M.env M.omega))
    (fun t => ∃ n s, M.mem n (t 3) ∧ M.atPair (t 2) n s ∧ M.atPair s (t 0) (t 1))
    (by int16410)
  change M.Rel I X R (fun i y => ∃ n s, M.mem n M.omega ∧
    M.atPair b n s ∧ M.atPair s i y) at hR
  obtain ⟨f,fm,prec⟩ := select hR (fun i hi => by
    obtain ⟨n,s,y,hn,bs,sy,hy⟩ := cover i hi
    exact ⟨y,hy,n,s,hn,bs,sy⟩)
  refine ⟨f,fm,?_⟩
  intro n s i y hn bs hi sy
  obtain ⟨m,t,hm,bt,tp⟩ := prec i hi
  have eq := agree m n t s i (M.app f i) y hm hn bt bs hi tp sy
  exact eq ▸ (fm.2 _ hi).2

theorem native_fuse_payload_bits {b I : M.obj}
    (cohere : ∀ n m s t i, M.mem n M.omega → M.mem m M.omega →
      M.atPair b n s → M.atPair b m t → M.mem i I → M.mem i n → M.mem i m →
      M.mem i s → M.mem i t) :
    ∃ a, M.sub a I ∧ ∀ n s i, M.mem n M.omega → M.atPair b n s →
      M.mem i I → M.mem i n → (M.mem i a ↔ M.mem i s) := by
  obtain ⟨a,ha⟩ := M.cut I (push b (M.env M.omega))
    (fun t => ∃ n s, M.mem n (t 2) ∧ M.atPair (t 1) n s ∧ M.mem (t 0) n ∧ M.mem (t 0) s)
    (by int16410)
  change ∀ i, M.mem i a ↔ M.mem i I ∧
    ∃ n s, M.mem n M.omega ∧ M.atPair b n s ∧ M.mem i n ∧ M.mem i s at ha
  refine ⟨a,fun i hi => ((ha _).mp hi).1,?_⟩
  intro n s i hn bs hi hin
  constructor
  · intro h
    obtain ⟨_,m,t,hm,bt,him,ht⟩ := (ha _).mp h
    exact cohere m n t s i hm hn bt bs hi him hin ht
  · exact fun h => (ha _).mpr ⟨hi,n,s,hn,bs,hin,h⟩

end IU13B1.RankClock
