import YuSaturation

/-! Local conclusions in a single arbitrary membership model. No Borel
determinacy or choice of a Borel code is asserted in this module. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical Program
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f : Real M → Real M} {U : Real M} {d k : N M}

/-- All invariant tests containing a positive closed set have a null
complement. Relative randomness hits them throughout a single cone. -/
theorem closed_test (dc : DC M)
    (g : Real M → Real M) (z : ∀ x, MartinLof x (g x))
    (l : k < pow d) (u : Cap U d k)
    (A : M.obj) (hi : ∀ r s : Real M, degree r = degree s → (M.mem r.v A ↔ M.mem s.v A))
    (h : ∀ r : Real M, ¬OpenAt U 0 r → M.mem r.v A) :
    (∃ B, M.sub B (M.power M.omega) ∧
      (∀ x : Real M, M.mem x.v B ↔ ¬M.mem x.v A) ∧ FairNull M B) ∧
    ∃ c, ∀ x, TLe c x → M.mem (g x).v A := by
  obtain ⟨_,B,_,_,a,_,b,w⟩ := saturation_full l u
  obtain ⟨C,v⟩ := sep (M.power M.omega) ((V.root M).mem (V.const A)).neg
  have t (r : Real M) : M.mem r.v C ↔ ¬M.mem r.v A := by
    rw [v,and_iff_right ((M.power_spec _ _).mpr r.sub)]
  have j : FairNull M C := by
    intro n
    obtain ⟨V,p,m⟩ := w n
    refine ⟨V,p,fun r e => m r ((b r).mpr ?_)⟩
    intro q
    obtain ⟨s,y,o⟩ := (a r).mp q
    exact (t r).mp e ((hi _ _ y).mpr (h _ o))
  exact ⟨⟨C,fun _ e => ((v _).mp e).1,t,j⟩,(cone_test_of_null_side dc g z A C t).2 j⟩

/-- Either the specified least-program field succeeds, or there is
a conull invariant saturation missed on an entire cone, or this precise
internal board has no winning strategy for either player. -/
theorem native_obstruction (hf : Field (fun x => (f x).v)) (hi : Invariant f) :
    (∃ c : Real M, Field (fun x => (candidate f c x).v) ∧ Invariant (candidate f c) ∧
      ∀ x, degree (f (after c x)) = degree (candidate f c x) ∧
        MartinLof x (candidate f c x) ∧
        ∀ i, i < index x (f (after c x)) → ¬Passes x (f (after c x)) i)
    ∨ (∃ (U : Real M) (A B : M.obj), Cap U (S 1) (S (ev 1)) ∧
      M.sub A (M.power M.omega) ∧ M.sub B (M.power M.omega) ∧
      (∀ r : Real M, M.mem r.v A ↔ ∃ i : N M,
        degree r = degree (readout r i) ∧ ¬OpenAt U 0 (readout r i)) ∧
      (∀ r s : Real M, degree r = degree s → (M.mem r.v A ↔ M.mem s.v A)) ∧
      (∀ r : Real M, M.mem r.v B ↔ ¬M.mem r.v A) ∧ FairNull M B ∧
      (∃ c : Real M, ∀ x, TLe c x → ¬M.mem (f x).v A) ∧
      ¬∃ t : Real M, ∀ x, TLe t x → M.mem (f x).v A)
    ∨ ∃ F : M.obj,
        (∀ z, M.mem z F ↔ ∃ a r : Real M,
          z = M.ordered (degree a) r.v ∧ degree (f a) = degree r) ∧
        (∀ a r, Member M F a r ↔ degree (f a) = degree r) ∧
        ¬Decided M F (S 1) (ev 1) := by
  obtain ⟨F,t,d,m⟩ := fixed_board_alternatives hf hi
  rcases m with p|⟨c,U,h,l,v⟩|n
  · exact .inl p
  · obtain ⟨A,B,p,q,a,b,e,w⟩ := saturation_full l h
    have miss (x) (y : TLe c x) : ¬M.mem (f x).v A := by
      intro m
      obtain ⟨r,g,o⟩ := (a _).mp m
      exact o (v x y r g)
    refine .inr (.inl ⟨U,A,B,h,p,q,fun r => (a r).trans (saturation_enumeration U r),
      b,e,w,⟨c,miss⟩,?_⟩)
    rintro ⟨s,g⟩
    exact miss _ (join_l c s) (g _ (join_r c s))
  exact .inr (.inr ⟨F,t,d,n⟩)

end IU8114
