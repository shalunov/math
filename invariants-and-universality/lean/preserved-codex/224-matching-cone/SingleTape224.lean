import ThinAE224
import IU222SectionsAD
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open IU221FO IU222FO IU222FO.Dyadic
variable {P : Real M → Prop}

theorem stripeNull (ad : AD M) (d : Region M P)
    (h : Vanishes (fun x => ¬P x)) (n : N M) :
    Vanishes (fun x => ¬P (stripe x n)) := by
  obtain ⟨B,p,q⟩ := conull_of_thin ad d h
  intro k
  obtain ⟨f,g,a,r⟩ := payments ad p k
  obtain ⟨C,L,W,c,u,l⟩ := reserve a r
  obtain ⟨X,e⟩ := seq_exists M (f:=fun z => (unword (hi z)).v)
    (unwordD (Num.norm (V.root M)).hi).v
  obtain ⟨T,t⟩ := graph_exists (t:=fun z => cp n (hi z))
    ((Num.const n).cp (Num.norm (V.root M)).hi)
  have ixT (i j) : ix M T i j = cp n j := by simp only [ix,t.fun_eq,hi_cp]
  have b : distinct M C L T := by
    intro i _ s v _ _ y
    rw [ixT,ixT] at y
    exact (cp_inj y).2
  apply (of_budget c b X).sub
  intro x bad
  have cover : AllOpen B (stripe x n) := byContradiction (fun z => bad (q _ z))
  obtain ⟨i,v⟩ := chunk_cover a k (cover (S k))
  let m := IU222FO.Dyadic.length k f i
  let w := Cyl (stripe x n) m
  refine ⟨cp i w,(u _).mpr ⟨i,w,rfl,_,rfl,v⟩,fun j hj => ?_⟩
  rw [l] at hj
  rw [ixT,IU222FO.row,e,hi_cp,view_eq,← stripe_bit]
  exact agreeCyl (unword_cyl w) j hj

theorem singletonThin (j : M.obj)
    (h : Typical M (single M j) (fun r => P (IU222FO.row M r j))) :
    Vanishes (fun x => ¬P x) := by
  intro k
  obtain ⟨B,L,W,U,T,X,b,s,e⟩ := h k
  have atj (i : N M) (hi : M.mem i.v B) (t) (ht : t < val M L i) :
      read M U (cp i t).v = j := single_mem.mp ((s _ hi).1 t ht)
  have a : distinct M B L T := fun i hi t w ht hw =>
    (s i hi).2 _ _ ht hw ((atj _ hi _ ht).trans (atj _ hi _ hw).symm)
  apply (of_budget b a X).sub
  intro x hx
  have r := RV.const (A:=base M) x
  obtain ⟨i,hi,v⟩ := e _ (rows_rowsOf r) (by
    change ¬P (IU222FO.row M _ j)
    rw [row_rowsOf r (single_mem.mpr rfl)]; exact hx)
  refine ⟨i,hi,fun t ht => ?_⟩
  have z := v t ht
  rwa [atj _ hi _ ht,row_rowsOf r (single_mem.mpr rfl)] at z

theorem singleTape (ad : AD M) (j : M.obj) (d : Region M P) :
    Typical M (single M j) (fun r => P (IU222FO.row M r j)) ↔ IU863.AE P := by
  refine ⟨fun h => ofThin (singletonThin j h),fun h => ?_⟩
  let e := array M (single M j) (fun _ => (0 : N M).v)
  have a : Numbered M (single M j) e :=
    ⟨fun i hi => by unfold e; rw [array_read (array_spec (V.const _)) hi]; exact (0:N M).ok,
      fun _ _ u v _ => (single_mem.mp u).trans (single_mem.mp v).symm⟩
  apply (sample_null ad a (P:=fun r => ¬P (IU222FO.row M r j))
    (fun x => (d (RV.view ((sampleD x _ _).rd (V.const _)))).neg)).mpr
  simp only [sample_at (single_mem.mpr (rfl : j=j))]
  exact stripeNull ad d (toThin h) _

end Joined224
