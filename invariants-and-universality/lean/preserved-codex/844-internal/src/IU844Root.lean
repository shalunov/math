import IU844Backward
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem WordSchedule.round (sch : WordSchedule A μ) (tb : Two b) (mp : Maps p K.val Y)
    (fy : FuncSpace l.val b Y) (fw : FuncSpace N.val b W)
    (kp : 0 < K) (bound : rad l ≤ N) (R : M) :
    ∃ g, WordMap μ N.val l.val W Y g ∧ Paid A.w (pow2 N).val (K+K).val R p K.val W g := by
  have base := stages (K := K) (l := l) (N := N) tb sch mp fy fw (add_pos kp kp) bound R
  obtain ⟨s,gs,_⟩ := A.zf.constant A.zero A.zero
  have ms : Maps s A.zero b := ⟨gs,fun x _ h => absurd h (A.ez x)⟩
  have ma : Matching p A.zero s K.val := fun _ _ _ _ x h => absurd h (A.ez x)
  have one : (1 : Num A) ≤ N := by
    have h := (rad_mono (Num.nonneg l)).trans bound
    unfold rad at h
    rwa [add_zero,zero_add] at h
  obtain ⟨g,mg,_,co,paid⟩ := base _ _ _ _ _ ms (Sub.refl _) ma (Sub.refl _)
    (fun _ _ _ h _ => h) (Size.self K) (Size.words N tb fw) (initial_enough N K one)
  refine ⟨g,⟨mg,?_,co⟩,paid⟩
  intro k v kl kv
  let i : Num A := ⟨k,A.zf.natSub A.hw l.mem k kl⟩
  obtain rfl := sch.1.1.unique kv (sch.2 i)
  exact (rad_mono (Num.succ_le.mpr (show i < l from kl))).trans bound

theorem scale_price (kp : 0 < K) (eq : B * pow2 d = pow2 N)
    (ed : pow2 d = factor n + factor n)
    (big : K ≤ factor n * u) (share : pow2 N * u ≤ (K+K) * v) : B ≤ v := by
  apply le_of_mul_le_mul_left _ (add_pos kp kp)
  calc
    (K+K)*B = B*(K+K) := mul_comm _ _
    _ ≤ B*(factor n*u+factor n*u) := mul_le_mul_of_nonneg_left (add_le_add big big) (Num.nonneg _)
    _ = pow2 N*u := by rw [← add_mul,← ed,← mul_assoc,eq]
    _ ≤ _ := share

theorem build_price (sch : WordSchedule A μ) (tb : Two b) (fy : FuncSpace l.val b Y)
    (ed : pow2 d = factor n + factor n) (kp : 0 < K) (mp : Maps p K.val Y)
    (hit : ∀ a, a ∈ᵐ R → ∃ X, Losses K.val p a X ∧ ∃ u : Num A, Size X u ∧ K ≤ factor n*u) :
    MatrixPrice A.w b μ d.val l.val Y R := by
  let N := rad l + d
  have dn : d ≤ N := le_add_self
  obtain ⟨W,fw⟩ := A.zf.mapsSpace N.val b
  obtain ⟨g,mg,paid⟩ := sch.round (K := K) (l := l) (N := N) tb mp fy fw kp (Num.self_le _ _) R
  obtain ⟨t,tw⟩ := (Size.words N tb fw).nonempty.1 (pow2_pos N)
  obtain ⟨Z,hZ⟩ := A.zf.cell W t d.val
  obtain ⟨B,sb,_,eq⟩ := hZ.size dn tw tb fw
  refine ⟨N.val,W,g,t,Z,N.mem,dn,fw,mg,tw,hZ,?_⟩
  intro a ar
  obtain ⟨X,lx,u,su,big⟩ := hit a ar
  obtain ⟨X',V,lx',lv,share⟩ := paid a ar
  obtain rfl := lx.unique lx' A.zf
  obtain ⟨u',v,su',sv,le⟩ := (share_iff (pow2 N) (K+K) X V).1 share
  obtain rfl := su.unique su'
  refine ⟨V,lv.sub,sb.embeds sv (scale_price kp eq ed big le),?_⟩
  intro s y h gy
  obtain ⟨_,y',gy',ny⟩ := (lv s).1 h
  exact mg.1.1.unique gy' gy ▸ ny

end IU844
