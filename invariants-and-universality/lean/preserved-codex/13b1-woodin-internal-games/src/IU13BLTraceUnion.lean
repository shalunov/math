import IU13BLTraceTests

/-! Union of the traces in the final model. The index is its entire
omega. The equality with the assigned value is only used on old inputs. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Lz Line.Intervals Line.Dyad
universe u
variable {M : ZFCModel.{u}} {L : Line M}
  {I J F f g A D A' D' P Q r t B T C W d H Y N E : M.obj}
variable {K U V X Z : M.obj}

theorem Traces.union (h : Traces M T C D) (c : Generated M (M.power M.omega) T C)
    (k : M.Map K M.omega U) (m : M.Map H M.omega V)
    (closed : ∀ j, M.mem j M.omega → Closed M (M.power M.omega) T (M.app K j))
    (cont : ∀ j, M.mem j M.omega → Continuous M (M.power M.omega) T (M.app H j))
    (zero : ∀ j, M.mem j M.omega → ∀ x, M.mem x (M.app K j) →
      Eventually M M.omega x → M.app (M.app H j) x = M.empty) :
    ∃ e W, M.Map e M.omega C ∧ M.mem W C ∧ UnionOf M e W ∧
      (∀ j, M.mem j M.omega → ∀ x,
        M.mem x (M.app e j) ↔ M.mem x (M.app K j) ∧ M.atPair D x (M.app (M.app H j) x)) ∧
      ∀ x y, (∃ j, M.mem j M.omega ∧ M.mem x (M.app K j)) →
        (∀ j, M.mem j M.omega → M.mem x (M.app K j) → M.app (M.app H j) x = y) →
        (M.mem x W ↔ M.atPair D x y) := by
  obtain ⟨R,r'⟩ := M.relate M.omega C (push K (push H (M.env D)))
    (fun s => ∃ a b, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) (s 0) b ∧
      ∀ x, M.mem x (s 1) ↔ M.mem x a ∧ ∃ y, M.atPair b x y ∧ M.atPair (s 4) x y)
    (by int16410)
  change M.Rel M.omega C R (fun i v => ∃ a b, M.atPair K i a ∧ M.atPair H i b ∧
    ∀ x, M.mem x v ↔ M.mem x a ∧ ∃ y, M.atPair b x y ∧ M.atPair D x y) at r'
  obtain ⟨e,em,q⟩ := select r' (fun j hj => by
    obtain ⟨v,hv,p⟩ := h _ _ (closed j hj) (cont j hj) (zero j hj)
    refine ⟨v,hv,_,_,(k.2 _ hj).2,(m.2 _ hj).2,fun x => (p x).trans (and_congr_right ?_)⟩
    intro hx
    have f := (cont _ hj).1
    exact ⟨fun z => ⟨_,(f.2 _ ((closed _ hj).1 _ hx)).2,z⟩,
      fun ⟨_,y,z⟩ => (map_at f y).symm ▸ z⟩)
  obtain ⟨W,w,u⟩ := c.sigma.union _ em
  have word (j) (hj : M.mem j M.omega) (x) :
      M.mem x (M.app e j) ↔ M.mem x (M.app K j) ∧ M.atPair D x (M.app (M.app H j) x) := by
    obtain ⟨a,b,ha,hb,p⟩ := q j hj
    rw [← map_at k ha,← map_at m hb] at p
    refine (p x).trans (and_congr_right ?_)
    intro hx
    have f := (cont _ hj).1
    exact ⟨fun ⟨_,y,z⟩ => (map_at f y).symm ▸ z,fun z => ⟨_,(f.2 _ ((closed _ hj).1 _ hx)).2,z⟩⟩
  refine ⟨e,W,em,w,u,word,?_⟩
  rintro x y ⟨i,hi,v⟩ l
  rw [u]
  constructor
  · rintro ⟨j,hj,p⟩
    obtain ⟨hx,a⟩ := (word j hj x).mp p
    rwa [l _ hj hx] at a
  · intro a
    exact ⟨i,hi,(word i hi x).mpr ⟨v,by rw [l _ hi v]; exact a⟩⟩

end IU13B.ModelBT.Wadge.Rank
