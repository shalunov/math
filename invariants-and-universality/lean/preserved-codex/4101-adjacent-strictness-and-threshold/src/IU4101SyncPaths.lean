import IU4101InternalRawVirtualPayload
import IU4102CanonicalLadderPlan
set_option autoImplicit false
set_option relaxedAutoImplicit false

/- First occurrences in varying rung streams. Only the coordinates of selected
   paths have to occur. There is no enumeration of an entire ground power set. -/
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

theorem seen_first (H : ZF V) {w g x : V} (hw : omega w)
    (seen : ∃ n : V, n ∈ w ∧ val g n x) :
    ∃ m, ∀ t, FirstReadback g w x t ↔ t = m := by
  obtain ⟨R,hr⟩ := sep H w (fun n => val g n x) (valF 1 0 2)
    (push g fun _ => x) (by intros; simp only [valS,push])
  obtain ⟨i,hi⟩ := seen
  obtain ⟨m,hm,least⟩ := H.2.1 R (fun e => e i ((hr i).mpr hi))
  obtain ⟨mw,mx⟩ := (hr m).mp hm
  have ow := omegaOrd H hw
  have first : FirstReadback g w x m :=
    ⟨mw,mx,fun j jm jx => least j jm ((hr j).mpr ⟨ow.1 m mw j jm,jx⟩)⟩
  refine ⟨m,fun t => ⟨fun th => ?_,fun e => e.symm ▸ first⟩⟩
  rcases compareOrd H (ordMember ow th.1) (ordMember ow mw) with (h|h)|h
  · exact (first.2.2 t h th.2.1).elim
  · exact h
  · exact (th.2.2 m h mx).elim

def RungDigit (w L F i b n t : V) : Prop :=
  ∃ j g x : V, rel L i n j ∧ val F j g ∧ val b n x ∧ FirstReadback g w x t

def rungDigitF (w L F i b n t : Nat) : IU4102.F :=
  ex (ex (ex (both (relF (L+3) (i+3) (n+3) 2) (both (valF (F+3) 2 1)
    (both (valF (b+3) (n+3) 0) (firstReadbackF 1 (w+3) 0 (t+3)))))))

theorem rungDigitS (s : Nat → V) (w L F i b n t : Nat) :
    sat (rungDigitF w L F i b n t) s ↔
      RungDigit (s w) (s L) (s F) (s i) (s b) (s n) (s t) := by
  simp only [rungDigitF,RungDigit,exS,andS,valS,relS,firstReadbackS,push]

def RungPath (w L F i b p : V) : Prop :=
  maps p w w ∧ ∀ n t, val p n t ↔ n ∈ w ∧ RungDigit w L F i b n t

def rungPathF (w L F i b p : Nat) : IU4102.F :=
  both (mapsF p w w) (.all (.all (iffF (valF (p+2) 1 0)
    (both (.mem 1 (w+2)) (rungDigitF (w+2) (L+2) (F+2) (i+2) (b+2) 1 0)))))

theorem rungPathS (s : Nat → V) (w L F i b p : Nat) :
    sat (rungPathF w L F i b p) s ↔
      RungPath (s w) (s L) (s F) (s i) (s b) (s p) := by
  simp only [rungPathF,RungPath,mapsS,andS,sat,iffS,valS,rungDigitS,push]

theorem rung_path_exists (H : ZF V) {w a I L F i b : V} (hw : omega w)
    (lad : ladder w a L) (fg : fam F (el I)) (bf : fam b (el w))
    (seen : ∀ n x, val b n x → ∃ j g t, rel L i n j ∧ val F j g ∧ t ∈ w ∧ val g t x) :
    ∃ p, ∀ q, RungPath w L F i b q ↔ q = p := by
  obtain ⟨p,pm,rd⟩ := makeGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩
    (RungDigit w L F i b)
    (ex (both (pairF 1 2 0) (rungDigitF 3 4 5 6 7 2 0)))
    (push w (push L (push F (push i fun _ => b))))
    (by intros; simp only [exS,andS,pairS,rungDigitS,push])
    (by rintro _ _ _ ⟨_,_,_,_,_,_,z⟩; exact z.1) (by
      intro n nw
      obtain ⟨x,bx⟩ := total bf nw
      obtain ⟨j,g,t,lj,jg,tw,gt⟩ := seen n x bx
      obtain ⟨m,first⟩ := seen_first H hw ⟨t,tw,gt⟩
      refine ⟨m,fun t' => ⟨?_,fun e => ⟨j,g,x,lj,jg,bx,(first t').mpr e⟩⟩⟩
      rintro ⟨r,h,y,lr,rh,by',ft⟩
      have er := ladderRankUnique lad lr lj
      subst r
      have eh := unique fg rh jg
      have ey := unique bf by' bx
      subst h
      subst y
      exact (first t').mp ft)
  exact ⟨p,fun q => ⟨fun h => graphValUnique H h.1 pm
    (fun n t => (h.2 n t).trans (rd n t).symm),fun e => e.symm ▸ ⟨pm,rd⟩⟩⟩

def RungRoster (w L F i f R : V) : Prop :=
  graph R (el w) (fun p => maps p w w) ∧
    ∀ k p, val R k p ↔ k ∈ w ∧ ∃ b, val f k b ∧ RungPath w L F i b p

def rungRosterF (w L F i f R : Nat) : IU4102.F :=
  both (rankFamF w R) (.all (.all (iffF (valF (R+2) 1 0)
    (both (.mem 1 (w+2)) (ex (both (valF (f+3) 2 0)
      (rungPathF (w+3) (L+3) (F+3) (i+3) 0 1)))))))

theorem rungRosterS (s : Nat → V) (w L F i f R : Nat) :
    sat (rungRosterF w L F i f R) s ↔
      RungRoster (s w) (s L) (s F) (s i) (s f) (s R) := by
  simp only [rungRosterF,RungRoster,rankFamS,andS,sat,iffS,valS,exS,rungPathS,push]
  refine ⟨fun ⟨g,rd⟩ => ⟨⟨?_,g.2⟩,rd⟩,fun ⟨g,rd⟩ => ⟨⟨?_,g.2⟩,rd⟩⟩
  · intro p hp
    obtain ⟨x,y,hx,_,pr⟩ := g.1 p hp
    exact ⟨x,y,hx,((rd x y).mp ⟨p,hp,pr⟩).2.choose_spec.2.1,pr⟩
  · intro p hp
    obtain ⟨x,y,hx,_,pr⟩ := g.1 p hp
    exact ⟨x,y,hx,trivial,pr⟩

theorem rung_roster (H : ZF V) {w a I L F i f B : V} (hw : omega w)
    (lad : ladder w a L) (fg : fam F (el I)) (fm : maps f w B)
    (paths : ∀ k b, val f k b → fam b (el w))
    (seen : ∀ k b n x, val f k b → val b n x →
      ∃ j g t, rel L i n j ∧ val F j g ∧ t ∈ w ∧ val g t x) :
    ∃ R, RungRoster w L F i f R := by
  apply makeGraph (A := el w) (B := fun p => maps p w w) H ⟨w,fun _ => Iff.rfl⟩
    (fun k p => ∃ b, val f k b ∧ RungPath w L F i b p)
    (ex (both (pairF 1 2 0) (ex (both (valF 4 3 0) (rungPathF 5 6 7 8 0 1)))))
    (push f (push w (push L (push F fun _ => i))))
    (by intros; simp only [exS,andS,pairS,valS,rungPathS,push])
    (fun _ _ _ ⟨_,_,z⟩ => z.1)
  intro k kw
  obtain ⟨b,kb⟩ := total fm kw
  obtain ⟨p,spec⟩ := rung_path_exists H hw lad fg (paths k b kb) (fun n x => seen k b n x kb)
  exact ⟨p,fun q => ⟨fun ⟨b',kb',h⟩ => (spec q).mp (unique fm kb' kb ▸ h),
    fun e => ⟨b,kb,(spec q).mpr e⟩⟩⟩

end IU4101InternalCollapse
