import FiniteNormSections1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w P a Z i x y : M.obj}

theorem Records.unit (r : Records M Q R f g w P a Z) (s : Sections M M.K Z X) :
    ∃ x, M.mem x X ∧ ∀ (J : GroupCode M) b, M.mem (diagram J b) Z →
      M.app x (diagram J b) = J.id := by
  obtain ⟨_,t⟩ := M.relate Z M.K (M.env Z) (fun u => Default M (u 0) (u 1))
    (by unfold Default Components; sets16410)
  obtain ⟨x,j,h⟩ := r.assemble s t (empty_finite M)
    (fun J b _ => ⟨J.id,J.unit_mem,fun _ => rfl,(default_iff J).mpr rfl⟩)
  exact ⟨x,j,fun J b u => (default_iff J).mp (h _ _ (((s _).mp j).1.2 _ u).2)⟩

theorem Records.add (r : Records M Q R f g w P a Z) (s : Sections M M.K Z X)
    (hx : M.mem x X) (hy : M.mem y X) : ∃ z, M.mem z X ∧ SumRows M x y z := by
  obtain ⟨mx,vx,A,l,u⟩ := (s _).mp hx
  obtain ⟨my,vy,B,h,v⟩ := (s _).mp hy
  obtain ⟨_,t⟩ := M.relate Z M.K (push x (M.env y)) (fun b => ∀ m n,
    M.atPair (b 2) (b 0) m → M.atPair (b 3) (b 0) n → Plus M (b 0) m n (b 1))
    (by unfold Plus Components Mult; sets16410)
  obtain ⟨z,hz,k⟩ := r.assemble s t (finite_union l h) (fun J d j => by
    refine ⟨_,product_mem J (vx _ _ j) (vy _ _ j),?_,?_⟩
    · intro no
      rw [u _ _ j (fun e => no ((M.laws.union_spec _ _).mpr
          ⟨A,(M.laws.pair_spec _ _ _).mpr (.inl rfl),e⟩)),
        v _ _ j (fun e => no ((M.laws.union_spec _ _).mpr
          ⟨B,(M.laws.pair_spec _ _ _).mpr (.inr rfl),e⟩))]
      exact (J.unit_law _ J.unit_mem).1
    · intro m n p q
      rw [← map_at mx p,← map_at my q]
      exact (plus_iff J (vx _ _ j) (vy _ _ j)).mpr rfl)
  exact ⟨z,hz,fun _ _ _ _ j p o => k _ _ o _ _ j p⟩

theorem Records.neg (r : Records M Q R f g w P a Z) (s : Sections M M.K Z X)
    (hx : M.mem x X) : ∃ z, M.mem z X ∧ InvRows M x z := by
  obtain ⟨mx,vx,A,l,u⟩ := (s _).mp hx
  obtain ⟨_,t⟩ := M.relate Z M.K (M.env x) (fun b => ∀ m,
    M.atPair (b 2) (b 0) m → Minus M (b 0) m (b 1))
    (by unfold Minus Components; sets16410)
  obtain ⟨z,hz,k⟩ := r.assemble s t l (fun J d j => by
    refine ⟨_,inverse_mem J (vx _ _ j),?_,?_⟩
    · intro no
      rw [u _ _ j no]
      exact inverse_identity J
    intro m p
    rw [← map_at mx p]
    exact (minus_iff J (vx _ _ j)).mpr rfl)
  exact ⟨z,hz,fun _ _ _ j p => k _ _ p _ j⟩

end IU1796.History
