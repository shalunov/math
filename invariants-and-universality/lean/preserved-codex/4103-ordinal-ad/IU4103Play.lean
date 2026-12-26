import IU4103Histories
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}

def pastIn (U r i h : V) := ∀ p, p ∈ h ↔ p ∈ U ∧ p ∈ r ∧ ∃ k, k ∈ i ∧ grade p k
def pastInF (U r i h : Nat) : F :=
  (.all (iffF (.mem 0 (h+1)) (both (.mem 0 (U+1)) (both (.mem 0 (r+1)) (ex (both (.mem 0 (i+2)) (gradeF 1 0)))))))

theorem pastInS (env : Nat → V) (U r i h : Nat) :
    sat (pastInF U r i h) env ↔ pastIn (env U) (env r) (env i) (env h) := by
  simp only [pastInF,pastIn,sat,iffS,andS,exS,gradeS,push]


def playF (p : F) : F := ex (ex (ex (both (pairF 3 2 1)
  (both (pastInF 5 4 2 0)
    (reindex (fun | 0 => 1 | 1 => 0 | 2 => 2 | n+3 => n+6) p)))))

theorem playS (p : F) (s : Nat → V) (D : V → V → V → Prop)
    (ev : ∀ i h y, sat p (push y (push h (push i s))) ↔ D i h y) (U T x : V) :
    stepAt (playF p) (push U s) T x ↔ ∃ i y h, pair x i y ∧ pastIn U T i h ∧ D i h y := by
  simp only [stepAt,playF,exS,andS,pairS,pastInS,push]
  apply exists_congr
  intro i
  apply exists_congr
  intro y
  apply exists_congr
  intro h
  refine and_congr_right fun _ => and_congr_right fun _ => Iff.trans ?_ (ev i h y)
  apply reindexSat
  intro k
  match k with
  | 0 | 1 | 2 | _+3 => rfl

def stepFn (D : V → V → V → Prop) (a b : V) := ∀ i, i ∈ a → ∀ h, maps h i b →
  ∃ y, y ∈ b ∧ ∀ z, z ∈ b → (D i h z ↔ z = y)

theorem play (H : ZF V) (oa : ord a) (D : V → V → V → Prop) (p : F) (s : Nat → V)
    (ev : ∀ i h y, sat p (push y (push h (push i s))) ↔ D i h y) (fn : stepFn D a b) :
    ∃ r, maps r a b ∧ ∀ i, i ∈ a → ∀ h, past r i h → ∀ y, val r i y → D i h y := by
  obtain ⟨X,xx⟩ := pairBound H a b
  obtain ⟨U,uu⟩ := sep H X (fun x => ∃ i y, i ∈ a ∧ y ∈ b ∧ pair x i y)
    (ex (ex (both (.mem 1 3) (both (.mem 0 4) (pairF 2 1 0)))))
    (push a (fun _ => b)) (by intro; simp only [exS,andS,sat,pairS,push])
  have u (i y x : V) (ia : i ∈ a) (yb : y ∈ b) (px : pair x i y) : x ∈ U :=
    (uu x).mpr ⟨xx i y x ia yb px,i,y,ia,yb,px⟩
  have e := playS p s D ev U
  have c : causal (playF p) (push U s) U a := by
    rintro i _ x _ ⟨y,xy⟩ T W read'
    refine (e T x).trans (Iff.trans ?_ (e W x).symm)
    have k (j z h : V) (q : pair x j z) : pastIn U T j h ↔ pastIn U W j h := by
      have ji := (pairInj q xy).1
      subst j
      have eqv (m : V) : (m ∈ U ∧ m ∈ T ∧ ∃ k, k ∈ i ∧ grade m k) ↔
          m ∈ U ∧ m ∈ W ∧ ∃ k, k ∈ i ∧ grade m k := by
        constructor
        · rintro ⟨mu,mt,a,ai,g⟩
          exact ⟨mu,(read' a ai m mu g).mp mt,a,ai,g⟩
        · rintro ⟨mu,mw,a,ai,g⟩
          exact ⟨mu,(read' a ai m mu g).mpr mw,a,ai,g⟩
      exact ⟨fun l m => (l m).trans (eqv m),fun l m => (l m).trans (eqv m).symm⟩
    exact ⟨fun ⟨j,z,h,q,l,v⟩ => ⟨j,z,h,q,(k j z h q).mp l,v⟩,
      fun ⟨j,z,h,q,l,v⟩ => ⟨j,z,h,q,(k j z h q).mpr l,v⟩⟩
  obtain ⟨T,_,t⟩ := stageRecursion H oa c
  obtain ⟨r,g⟩ := sep H T (fun x => ∃ i y, i ∈ a ∧ y ∈ b ∧ pair x i y)
    (ex (ex (both (.mem 1 3) (both (.mem 0 4) (pairF 2 1 0)))))
    (push a (fun _ => b)) (by intro; simp only [exS,andS,sat,pairS,push])
  have out (x : V) (xr : x ∈ r) := ((g x).mp xr).2
  -- Filter the table before a stage, discarding non-pairs and wrong types.
  have rowEq (i : V) (ia : i ∈ a) (h : V) (hp : past r i h) (y : V) :
      val r i y ↔ y ∈ b ∧ D i h y := by
    have k : pastIn U T i h := by
      intro x
      rw [hp x]
      constructor
      · rintro ⟨xr,q⟩
        obtain ⟨xt,j,z,ja,zb,pj⟩ := (g x).mp xr
        exact ⟨u _ _ _ ja zb pj,xt,q⟩
      · rintro ⟨xu,xt,j,ji,z,pj⟩
        have ja := oa.1 _ ia _ ji
        obtain ⟨_,l,v,_,vb,pl⟩ := (uu x).mp xu
        have zb : z ∈ b := (pairInj pl pj).2 ▸ vb
        exact ⟨(g x).mpr ⟨xt,j,z,ja,zb,pj⟩,j,ji,z,pj⟩
    constructor
    · rintro ⟨x,xr,px⟩
      obtain ⟨xt,j,z,_,zb,pj⟩ := (g x).mp xr
      obtain ⟨rfl,rfl⟩ := pairInj pj px
      obtain ⟨l,v,q,pl,lq,d⟩ := (e T x).mp ((t j ia x (u j z x ia zb pj) ⟨z,pj⟩).mp xt)
      obtain ⟨rfl,rfl⟩ := pairInj pl pj
      have eq := ext H fun m => (lq m).trans (k m).symm
      exact ⟨zb,eq ▸ d⟩
    · rintro ⟨yb,d⟩
      obtain ⟨x,px⟩ := pairExists H i y
      exact ⟨x,(g x).mpr ⟨(t i ia x (u i y x ia yb px) ⟨y,px⟩).mpr
        ((e T x).mpr ⟨i,y,h,px,k,d⟩),i,y,ia,yb,px⟩,px⟩
  refine ⟨r,⟨out,?_⟩,fun i ia h hp y v => ((rowEq i ia h hp y).mp v).2⟩
  obtain ⟨B,q⟩ := sep H a (fun i => ¬ ∃ y, ∀ z, val r i z ↔ z = y)
    (.imp (ex (.all (iffF (valF 3 2 0) (.eq 0 1)))) .bot)
    (fun _ => r) (by intro; simp only [sat,Not,exS,iffS,valS,push])
  intro k ka
  apply Classical.byContradiction
  intro bad'
  obtain ⟨i,ib,m⟩ := H.2.1 B (fun o => o k ((q k).mpr ⟨ka,bad'⟩))
  obtain ⟨ia,no⟩ := (q i).mp ib
  obtain ⟨h,hp⟩ := pastExists H r i
  have gm : maps h i b := by
    constructor
    · intro x hx
      obtain ⟨xr,j,ji,z,pj⟩ := (hp x).mp hx
      obtain ⟨l,v,_,vb,pl⟩ := out x xr
      exact ⟨j,z,ji,(pairInj pl pj).2 ▸ vb,pj⟩
    · intro j ji
      have exy : ∃ y, ∀ z, val r j z ↔ z = y :=
        Classical.byContradiction fun n => m j ji ((q j).mpr ⟨oa.1 i ia j ji,n⟩)
      obtain ⟨y,l⟩ := exy
      exact ⟨y,fun z => (valPast hp).trans ((and_iff_right ji).trans (l z))⟩
  obtain ⟨y,yb,f⟩ := fn i ia h gm
  exact no ⟨y,fun z => (rowEq i ia h hp z).trans
    ⟨fun ⟨zb,d⟩ => (f z zb).mp d,fun a' => a'.symm ▸ And.intro yb ((f y yb).mpr rfl)⟩⟩
end IU4103
