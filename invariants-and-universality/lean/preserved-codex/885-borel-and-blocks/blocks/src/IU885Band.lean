import IU885Fair

/-! A finite union of cylinders at an arbitrary internal level. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {c f μ n D E A B T X x U Y w a b d z : M}

def Band (n D A : M) := ∀ x, x ∈ₘ A ↔ Tape x ∧ Cyl n D x

theorem make_band (n D : M) : ∃ A, Band n D A := by
  obtain ⟨A,e⟩ := separation (power ωₘ) (Cyl n D) (by iu884_formula)
  exact ⟨A,fun x => (e x).trans (and_congr power_spec Iff.rfl)⟩

theorem Band.sub (h : Band n D A) : Sub A (power ωₘ) :=
  fun x k => power_spec.mpr ((h x).mp k).1

theorem Band.borel (h : Band n D A) (m : n ∈ₘ ωₘ) : IU845.Borel ωₘ (power ωₘ) A := by
  refine open_borel ⟨h.sub,fun x k => ?_⟩
  obtain ⟨_,r,e,u⟩ := (h x).mp k
  exact ⟨n,r,nat_sub _ m,Column.ordinal_finite m,u,fun y t j => (h y).mpr ⟨t,r,e,j⟩⟩

theorem match_cap (w' : w ∈ₘ power n) : IU845.MatchBits n w x ↔ cap x n = w := by
  constructor
  · intro h
    exact ZF.ext fun i => (mem_cap _ _ _).trans
      ⟨fun a => (h i a.2).mpr a.1,fun a =>
        ⟨(h i (power_spec.mp w' i a)).mp a,power_spec.mp w' i a⟩⟩
  · rintro rfl i k
    exact (mem_cap _ _ _).trans (and_iff_left k)

theorem Band.partition (h : Band n D T) (p : Band n E A) (u : IU845.Cylinder (power ωₘ) n w B)
    (k : w ∈ₘ power n) (v : ¬w ∈ₘ E) (s : ∀ a, a ∈ₘ D ↔ a ∈ₘ E ∨ a = w) :
    IU845.Union A B T ∧ IU845.Disjoint A B := by
  constructor
  · intro x
    change x ∈ₘ T ↔ x ∈ₘ A ∨ IU845.E x B
    rw [h,p,u,cyl_iff,cyl_iff,s,match_cap k]
    change Tape x ∧ _ ↔ Tape x ∧ _ ∨ x ∈ₘ power ωₘ ∧ _
    rw [power_spec]
    exact and_or_left
  · intro x hx j
    have q := (cyl_iff.mp ((p x).mp hx).2)
    have e := (match_cap k).mp ((u x).mp j).2
    exact v (e ▸ q)

theorem union_image (i : Image f A X) (j : Image f B Y) (k : Image f T U)
    (u : IU845.Union A B T) : union2 X Y U := by
  intro s
  change s ∈ₘ U ↔ s ∈ₘ X ∨ s ∈ₘ Y
  rw [k,i,j]
  constructor
  · rintro ⟨p,a,e⟩
    exact ((u p).mp a).elim (fun d => .inl ⟨p,d,e⟩) (fun d => .inr ⟨p,d,e⟩)
  · rintro (⟨p,a,e⟩|⟨p,a,e⟩)
    · exact ⟨p,(u _).mpr (.inl a),e⟩
    · exact ⟨p,(u _).mpr (.inr a),e⟩

theorem Law.bound_union (h : Law c f μ) (ad : AD M) (j : IU845.Union A B T)
    (l : IU845.Disjoint A B) (p : edge μ A a) (q : edge μ B b) (s : edge μ T z)
    (r t v : Price M) (hr : ¬code r ∈ₘ a) (ht : ¬code t ∈ₘ b) (m : r + t ≤ v) :
    ¬code v ∈ₘ z := by
  obtain ⟨X,i,hx,vx⟩ := h.image p
  obtain ⟨Y,k,hy,vy⟩ := h.image q
  obtain ⟨U,u,_,vu⟩ := h.image s
  have hd : IU845.Disjoint X Y := by
    intro y yx yy
    obtain ⟨x,w,e⟩ := (i y).mp yx
    exact l _ w ((h.bij.inj.read_image k e).mp yy)
  intro a'
  obtain ⟨g,e,y,z',b'⟩ := (split_price ad hx hy (union_image i k u j) hd v).mp
    ((price_read vu v).mp a')
  have d : g ≤ r := y.elim (fun a => a.symm ▸ r.nonneg) (fun w => Q.not_lt.mp
    fun t => hr ((price_read vx r).mpr (w.down t.le)))
  have d' : e ≤ t := z'.elim (fun a => a.symm ▸ t.nonneg) (fun w => Q.not_lt.mp
    fun l => ht ((price_read vy t).mpr (w.down l.le)))
  exact (not_lt_of_ge ((Q.add_le_add d d').trans m)) b'
end InvariantsUniversality.Internal884.Q885.Transfer
