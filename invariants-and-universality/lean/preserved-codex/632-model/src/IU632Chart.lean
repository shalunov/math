import IU632RowChart
import IU632MatchedPlay
import IU632Compare

/-! One internal full quotient family for both orders of the same comparison. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem row_decision (ad : AD M) {T : M.obj → M.obj → M.obj → M.obj → Prop}
    (h : RowTest M T) :
    ∃ w : Fn M, Chain w ∧ ∀ x y, Matched w x → Matched w y →
      (compareRows T x ↔ compareRows T y) := by
  obtain ⟨W,hw,spec⟩ := compare_game h
  rcases ad W hw with ⟨s,hs,i⟩|⟨s,hs,ii⟩
  · obtain ⟨w,hw,r⟩ := matched_first hs
    have win (x) (hx : Matched w x) : compareRows T x := by
      obtain ⟨p,q,hp,hq,follow,e⟩ := r x hx
      exact (compare_e0 e).mp ((spec p q hp hq).mp
        ((i p q hp hq (fun n => by simpa using follow n)).mpr trivial))
    exact ⟨w,hw,fun x y u v => iff_of_true (win x u) (win y v)⟩
  · have win (x) (hx : Matched (Sparse.pool s) x) : ¬ compareRows T x := by
      obtain ⟨p,q,hp,hq,follow,rfl⟩ := matched_second hs hx
      intro k
      exact (ii p q hp hq (fun n => by simpa using follow n)).mp ((spec p q hp hq).mpr k)
    exact ⟨_,Sparse.pool_chain hs,fun x y u v => iff_of_false (win x u) (win y v)⟩

def imageRel (X : Real M → Real M) (q r : M.obj) :=
  ∃ x : Real M, q = cls x ∧ r = cls (X x)

theorem image_full {X : Real M → Real M} (d : Acts X) (e : Reduces X) :
    ∃ R, full M.mem R (quot M) ∧ ∀ a, M.mem a R ↔ ∃ x, a = cls (X x) := by
  let f := fun q => pick M.empty (imageRel X q)
  have vf : V (base M) f := by
    apply V.pick (r:=imageRel X) (V.const _)
    unfold imageRel
    repeat' first | with_reducible apply v_cls | with_reducible apply d.rv | fo5
  have same (x y) : cls (X x) = cls (X y) ↔ cls x = cls y := by
    rw [cls_eq,cls_eq,e]
  have valx (x) : f (cls x) = cls (X x) := by
    apply pick_spec (p:=imageRel X (cls x)) ⟨x,rfl,rfl⟩
    rintro z ⟨y,hy,rfl⟩
    exact (same y x).mpr hy.symm
  obtain ⟨R,hR⟩ := IU823FO.replace (quot M) vf
  have im (a) : M.mem a R ↔ ∃ x, a = cls (X x) := by
    rw [hR]
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨x,rfl⟩ := (mem_quot _ _).mp hq
      exact ⟨x,valx x⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(mem_quot _ _).mpr ⟨x,rfl⟩,(valx x).symm⟩
  obtain ⟨g,hg,ap⟩ := graph_exists_on (quot M) (B:=fun x => M.mem x R) vf
    (fun a ha => (hR _).mpr ⟨a,ha,rfl⟩)
  refine ⟨R,⟨?_,g,hg,?_⟩,im⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := (im _).mp ha
    exact (mem_quot _ _).mpr ⟨_,rfl⟩
  intro a ha
  obtain ⟨q,hq,rfl⟩ := (hR a).mp ha
  refine ⟨q,⟨hq,ap q hq⟩,?_⟩
  rintro r ⟨hr,b⟩
  have k := (read_spec hg (ap r hr)).symm.trans (read_spec hg b)
  obtain ⟨x,rfl⟩ := (mem_quot _ _).mp hq
  obtain ⟨y,rfl⟩ := (mem_quot _ _).mp hr
  rw [valx,valx] at k
  exact (same _ _).mp k

theorem row_swap (ad : AD M) {T : M.obj → M.obj → M.obj → M.obj → Prop}
    (h : RowTest M T) :
    ∃ R u v, full M.mem R (quot M) ∧ M.mem u (quot M) ∧ M.mem v (quot M) ∧
      ∀ a b, M.mem a R → M.mem b R → a ≠ b → (T a b u v ↔ T u v a b) := by
  obtain ⟨w,hw,k⟩ := row_decision ad h
  obtain ⟨X,z,t,d,e,m⟩ := row_chart hw
  obtain ⟨R,r,im⟩ := image_full d e
  refine ⟨R,cls z,cls t,r,(mem_quot _ _).mpr ⟨_,rfl⟩,(mem_quot _ _).mpr ⟨_,rfl⟩,?_⟩
  intro a b ha hb ne
  obtain ⟨x,rfl⟩ := (im _).mp ha
  obtain ⟨y,rfl⟩ := (im _).mp hb
  obtain ⟨f,g⟩ := m x y (fun eq => ne ((cls_eq _ _).mpr ((e _ _).mpr eq)))
  exact (compare_four _ _ _ _).symm.trans ((k _ _ f g).trans (compare_four _ _ _ _))

theorem full_other {R : M.obj} (h : full M.mem R (quot M)) (a : M.obj) :
    ∃ b, M.mem b R ∧ a ≠ b := by
  let x : Real M := ⟨M.empty,fun i hi => (M.empty_spec _ hi).elim⟩
  let y : Real M := ⟨M.omega,fun _ hy => hy⟩
  have e : cls x ≠ cls y := by
    intro u
    obtain ⟨n,hn⟩ := (cls_eq _ _).mp u
    exact M.empty_spec _ (((bits_iff _ _ _).mp (hn n (refl _))).mpr n.ok)
  obtain ⟨_,f,hf,ij⟩ := h
  have hx := (mem_quot M _).mpr ⟨x,rfl⟩
  have hy := (mem_quot M _).mpr ⟨y,rfl⟩
  obtain ⟨b,⟨hb,bx⟩,_⟩ := hf.2 _ hx
  obtain ⟨c,⟨hc,cy⟩,_⟩ := hf.2 _ hy
  by_cases u : a = b
  · refine ⟨c,hc,?_⟩
    intro v
    have k := u.symm.trans v
    exact e ((ij _ hc).unique ⟨hx,k ▸ bx⟩ ⟨hy,cy⟩)
  exact ⟨b,hb,u⟩

end InvariantsUniversality.Chapter6.InternalJ
