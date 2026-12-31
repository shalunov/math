import Directed.Column
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

/-- Decode a successful certificate by a search over finite internal
proof tables. The indices are unrestricted model naturals. -/
theorem implement_le (h : Finite.Implements X i (bit Y)) : TLe Y X := by
  let D := fun n t => Finite.Verified X (lo t) ∧ Finite.Row (lo t) i n (hi t)
  have g : Check (bit X) (fun k => D (lo k) (hi k)) :=
    (Finite.verifiedPC X ident.right.left).both
      (Finite.rowPC ident.right.left (kon _) ident.left ident.right.right)
  have v (n) : ∃ t, D n t := by
    obtain ⟨t,a,b⟩ := h.gives n
    refine ⟨cp t (bit Y n),?_⟩
    simp only [D,lo_cp,hi_cp]; exact ⟨a,b⟩
  obtain ⟨f,c,t⟩ := choose_check (P:=D) g v
  exact c.right.cong (fun n => ((h n _).mp ⟨_,t n⟩).symm)

def Pays (L : Real M → Real M → Prop) (X W E : Real M) :=
  ∃ U V, TLe U (join X E) ∧ TLe V (join W E) ∧ L U V

def Shared (L : Real M → Real M → Prop) (X W : Real M) :=
  ¬AE (fun E => ¬Pays L X W E)

def Trial (L : Real M → Real M → Prop) (X W : Real M) (i j : N M) (E : Real M) :=
  ∃ U V, Finite.Implements (join X E) i (bit U) ∧
    Finite.Implements (join W E) j (bit V) ∧ L U V

variable {L : Real M → Real M → Prop}

theorem trialD (d : BiRegion M L) (X W : Real M) :
    ChoiceDef M (fun i E => Trial L X W (lo i) (hi i) E) := by
  intro Γ A i x a b
  apply D.exR
  apply D.exR
  let u := (RV.view (V.last A)).up
  let v := RV.view (V.last A.up)
  exact (Program.implementsD ((RV.const X).join b.up.up) a.up.up.lo u).and
    ((Program.implementsD ((RV.const W).join b.up.up) a.up.up.hi v).and (d u v))

theorem paysD (d : BiRegion M L) (X W : Real M) : Region M (Pays L X W) := by
  intro Γ A x b
  apply D.exR
  apply D.exR
  let u := (RV.view (V.last A)).up
  let v := RV.view (V.last A.up)
  exact (D.TLe u ((RV.const X).join b.up.up)).and
    ((D.TLe v ((RV.const W).join b.up.up)).and (d u v))

/-- A single pair of ordinary oracle programs succeeds with positive
probability. The pointwise quantification over outputs in Shared loses
no uniformity in the choice of that pair. -/
theorem shared_iff (ad : AD M) (d : BiRegion M L) :
    Shared L X W ↔ ∃ i j, ¬AE (fun E => ¬Trial L X W i j E) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    have l (n : N M) : AE (fun E => ¬Trial L X W (lo n) (hi n) E) :=
      not_not.mp fun u => g ⟨_,_,u⟩
    apply h
    apply (all_fair (F:=fun n E => ¬Trial L X W (lo n) (hi n) E) ad
      (fun i E => (trialD d X W i E).neg) l).mono
    rintro E v ⟨U,V,a,b,r⟩
    obtain ⟨i,u⟩ := Finite.compile a
    obtain ⟨j,w⟩ := Finite.compile b
    exact (show ¬Trial L X W i j E from by simpa only [lo_cp,hi_cp] using v (cp i j))
      ⟨_,_,u,w,r⟩
  rintro ⟨i,j,h⟩ t
  apply h
  apply t.mono
  rintro E g ⟨U,V,u,v,r⟩
  exact g ⟨_,_,implement_le u,implement_le v,r⟩

theorem shared_mono (h : Shared L X W) (a : TLe X U) (b : TLe W V) : Shared L U V := by
  intro g
  apply h
  apply g.mono
  rintro E w ⟨A,B,l,r,q⟩
  exact w ⟨A,B,l.trans (join_le (a.trans (join_l _ _)) (join_r _ _)),
    r.trans (join_le (b.trans (join_l _ _)) (join_r _ _)),q⟩

theorem exchange (X Y Z : Real M) : TLe (join (join X Y) Z) (join X (join Y Z)) :=
  join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
    ((join_r _ _).trans (join_r _ _))

/-- Two independent coin inputs can be used as the old shared tape. -/
theorem fresh_no_pay (ad : AD M) (d : BiRegion M L) (h : ¬Shared L X W) :
    AE (fun Y => ¬Shared L (join X Y) (join W Y)) := by
  have g := fubini_out false ad (P:=fun E => ¬Pays L X W E)
    (fun e => (paysD d X W e).neg) (not_not.mp h)
  apply g.mono
  intro Y q v
  apply v
  apply q.mono
  rintro Z e ⟨A,B,a,b,c⟩
  exact e ⟨_,_,a.trans (exchange X Y Z),b.trans (exchange W Y Z),c⟩
end Directed
