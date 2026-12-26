import IU632ShiftCode
import IU632Binary
import IU632Compress
import IU632Stretch
import IU632Schroeder

/-! The reverse injection uses growing triangular gaps to prevent a nonzero shift. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def StretchGraph (H : Real M → Real M) (a b : M.obj) :=
  ∃ x : Real M, a = cls x ∧ ∃ w, wordOK M w ∧ repeats (val M w) = H x ∧ b = orbit (val M w)

theorem quot_embeds (M : Model.{u}) : Embeds M (quot M) (space M) := by
  obtain ⟨H,d,h⟩ := stretch M
  let f := fun a => pick M.empty (StretchGraph H a)
  have vf : V (base M) f := by
    apply V.pick (r:=StretchGraph H) (V.const _)
    unfold StretchGraph
    have rt {Γ : Type u} {A : Ctx M Γ} {x y : Γ → Real M} (hx : RV A x) (hy : RV A y) :
        D A (fun a => x a = y a) :=
      (hx.v.eq hy.v).congr fun _ => ⟨Real.ext,congrArg Real.v⟩
    repeat' first | with_reducible apply rt | with_reducible apply v_cls
                  | with_reducible apply d_word | with_reducible apply rv_repeats
                  | with_reducible apply v_orbit | with_reducible apply d.rv | fo5
  have same {x y : Real M} {p q : Fn M}
      (ip : Inside p) (iq : Inside q) (hp : Admissible p) (hq : Admissible q)
      (u : repeats p = H x) (v : repeats q = H y) :
      orbit p = orbit q ↔ cls x = cls y := by
    rw [orbit_tail ip iq hp hq,u,v,h x y,cls_eq]
  have spec (x : Real M) :
      ∃ p, Inside p ∧ Admissible p ∧ repeats p = H x ∧ f (cls x) = orbit p := by
    obtain ⟨p,ip,hp,e⟩ := repeats_surj (H x)
    refine ⟨p,ip,hp,e,?_⟩
    apply pick_spec (p:=StretchGraph H (cls x))
      ⟨x,rfl,graphOf p,word_ok ip hp,by rw [ip.graph.fun_eq,e],by rw [ip.graph.fun_eq]⟩
    rintro b ⟨y,hy,w,hw,u,rfl⟩
    exact (same ⟨w,hw.1⟩ ip hw.2 hp u e).mpr hy.symm

  obtain ⟨g,hg,k⟩ := graph_exists_on (quot M) (B:=fun b => M.mem b (space M)) vf (by
    intro a ha
    obtain ⟨x,rfl⟩ := (mem_quot _ _).mp ha
    obtain ⟨p,i,u,_,e⟩ := spec x
    exact (mem_space _ _).mpr ⟨p,i,u,e⟩)
  refine ⟨g,hg,?_⟩
  intro a b ha hb e
  rw [read_spec hg (k _ ha),read_spec hg (k _ hb)] at e
  obtain ⟨x,rfl⟩ := (mem_quot _ _).mp ha
  obtain ⟨y,rfl⟩ := (mem_quot _ _).mp hb
  obtain ⟨p,ip,hp,u,ex⟩ := spec x
  obtain ⟨q,iq,hq,v,ey⟩ := spec y
  rw [ex,ey] at e
  exact (same ip iq hp hq u v).mp e

def TableGraph (M : Model.{u}) (a b : M.obj) :=
  ∃ w, M.mem w a ∧ b = cls (binaryTable (shiftCode (repeats (val M w))))

theorem space_embeds (M : Model.{u}) : Embeds M (space M) (quot M) := by
  let f := fun a => pick M.empty (TableGraph M a)
  have vf : V (base M) f := by
    apply V.pick (r:=TableGraph M) (V.const _)
    unfold TableGraph
    repeat' first | with_reducible apply v_cls | with_reducible apply rv_repeats
                  | with_reducible apply rv_binaryTable | with_reducible apply fn_shiftCode | fo5
  have internal (x : Real M) : Inside (shiftCode x) :=
    (fn_shiftCode (A:=base M) (RV.const x)).internal M.empty
  have spec {p} (ip : Inside p) (hp : Admissible p) :
      f (orbit p) = cls (binaryTable (shiftCode (repeats p))) := by
    apply pick_spec (p:=TableGraph M (orbit p))
      ⟨graphOf p,(mem_orbit ip _).mpr ⟨word_ok ip hp,by rw [ip.graph.fun_eq]; exact F.refl _⟩,
        by rw [ip.graph.fun_eq]⟩
    rintro b ⟨w,hw,rfl⟩
    obtain ⟨k,e⟩ := (mem_orbit ip _).mp hw
    rw [cls_eq,binaryTable_iff (internal _) (internal _),shiftCode_iff]
    exact (orbit_tail ⟨w,k.1⟩ ip k.2 hp).mp ((orbit_eq ip ⟨w,k.1⟩ k.2).mpr e).symm
  obtain ⟨g,hg,k⟩ := graph_exists_on (space M) (B:=fun b => M.mem b (quot M)) vf (by
    intro a ha
    obtain ⟨p,ip,hp,rfl⟩ := (mem_space _ _).mp ha
    exact (mem_quot _ _).mpr ⟨_,spec ip hp⟩)
  refine ⟨g,hg,?_⟩
  intro a b ha hb e
  rw [read_spec hg (k _ ha),read_spec hg (k _ hb)] at e
  obtain ⟨p,ip,hp,rfl⟩ := (mem_space _ _).mp ha
  obtain ⟨q,iq,hq,rfl⟩ := (mem_space _ _).mp hb
  rw [spec ip hp,spec iq hq,cls_eq,binaryTable_iff (internal _) (internal _),shiftCode_iff] at e
  exact (orbit_tail ip iq hp hq).mpr e

theorem chan_meehan_10_6 (M : Model.{u}) : Equinumerous M (space M) (quot M) :=
  schroeder (space_embeds M) (quot_embeds M)

end InvariantsUniversality.Chapter6.InternalJ
