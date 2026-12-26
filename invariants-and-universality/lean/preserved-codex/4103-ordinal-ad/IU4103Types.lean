import IU4103Residual
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

theorem asymm (H : ZF V) {x y : V} (h : x ∈ y) (k : y ∈ x) : False := by
  obtain ⟨p,g⟩ := H.2.2.2.1 x y
  have xp := (g x).mpr (.inl rfl)
  have yp := (g y).mpr (.inr rfl)
  obtain ⟨z,hz,m⟩ := H.2.1 p (fun e => e x xp)
  rcases (g z).mp hz with e|e
  · exact m y (e.symm ▸ k) yp
  · exact m x (e.symm ▸ h) xp

theorem antisymm (H : ZF V) {x y : V} (h : le x y) (k : le y x) : x = y := by
  rcases h with h|h
  · exact k.elim (fun l => (asymm H h l).elim) Eq.symm
  · exact h

theorem ordMember {t x : V} (ht : ord t) (hx : x ∈ t) : ord x :=
  ⟨ht.2 _ hx,fun _ hy => ht.2 _ (ht.1 _ hx _ hy)⟩

theorem tailUnique (H : ZF V) {u v i j : V} (a : tail u v i) (b : tail u v j) :
    i = j := antisymm H (tailAntitone H (fun _ h => h) a b)
      (tailAntitone H (fun _ h => h) b a)

theorem restrictTail (H : ZF V) {u v d f i x : V} (hv : ord v) (hd : ord d)
    (g : graph f (el d) (fun x => x ∈ v ∧ x ∉ u))
    (onto : ∀ y, y ∈ v → y ∉ u → ∃ j, val f j y)
    (mon : ∀ j k y z, val f j y → val f k z → (j ∈ k ↔ y ∈ z))
    (w : val f i x) : tail u x i := by
  obtain ⟨id',xv,_⟩ := typed g w
  obtain ⟨r,hr,e⟩ := makeGraph (A := el i) (B := fun y => y ∈ x ∧ y ∉ u) H
    ⟨i,fun _ => Iff.rfl⟩ (val f) (ex (both (pairF 1 2 0) (valF 3 2 0))) (fun _ => f)
    (by intros; simp only [exS,andS,pairS,valS,push])
    (fun j y h b => ⟨(mon j i y x b w).mp h,(typed g b).2.2⟩)
    (fun j h => g.2 j (hd.1 _ id' _ h))
  refine ⟨ordMember hd id',r,hr,?_,fun j k y z h b =>
    mon j k y z ((e j y).mp h).2 ((e k z).mp b).2⟩
  intro y yx yu
  obtain ⟨j,h⟩ := onto y (hv.1 _ xv _ yx) yu
  exact ⟨j,(e j y).mpr ⟨(mon j i y x h w).mpr yx,h⟩⟩

theorem shorter (H : ZF V) {u x y i j : V} (hy : ord y)
    (xy : x ∈ y) (xu : x ∉ u) (ti : tail u x i) (tj : tail u y j) : i ∈ j := by
  obtain ⟨oj,f,g,s,m⟩ := tj
  obtain ⟨k,hk⟩ := s x xy xu
  have t := restrictTail H hy oj g s m hk
  exact (tailUnique H t ti) ▸ (typed g hk).1

theorem tailStep (H : ZF V) {u v : V} (hv : ord v)
    (prev : ∀ y, y ∈ v → ∃ i, tail u y i) : ∃ d, tail u v d := by
  obtain ⟨S,hS⟩ := sep H v (fun y => y ∉ u) (.imp (.mem 0 1) .bot) (fun _ => u)
    (by intro; simp only [sat,push,Not])
  obtain ⟨d,k⟩ := H.2.2.2.2.2.2.2 (tailF 2 1 0) (fun _ => u) S (by
    intro y hy
    obtain ⟨i,ti⟩ := prev y ((hS y).mp hy).1
    refine ⟨i,?_⟩
    intro z
    simp only [tailS,push]
    exact ⟨fun tz => tailUnique H tz ti,fun eq => eq.symm ▸ ti⟩)
  have hd (i : V) : i ∈ d ↔ ∃ y, y ∈ S ∧ tail u y i := by
    simpa only [tailS,push] using k i
  have od : ord d := by
    constructor
    · intro i hi j ji
      obtain ⟨y,hy,oi,f,g,s,m⟩ := (hd i).mp hi
      obtain ⟨x,b⟩ := total g ji
      obtain ⟨xy,xu⟩ := (typed g b).2
      have yv := ((hS y).mp hy).1
      exact (hd j).mpr ⟨x,(hS x).mpr ⟨hv.1 y yv _ xy,xu⟩,
        restrictTail H (ordMember hv yv) oi g s m b⟩
    · intro i hi
      obtain ⟨_,_,t⟩ := (hd i).mp hi
      exact t.1.1
  have mono {x y i j : V} (hx : x ∈ S) (hy : y ∈ S)
      (ti : tail u x i) (tj : tail u y j) (xy : x ∈ y) : i ∈ j :=
    shorter H (ordMember hv ((hS y).mp hy).1) xy ((hS x).mp hx).2 ti tj
  obtain ⟨f,g,e⟩ := makeGraph (A := el d) (B := fun x => x ∈ v ∧ x ∉ u) H
    ⟨d,fun _ => Iff.rfl⟩ (fun i x => x ∈ S ∧ tail u x i)
    (ex (both (pairF 1 2 0) (both (.mem 0 3) (tailF 4 0 2)))) (push S (fun _ => u))
    (by intros; simp only [exS,andS,pairS,tailS,sat,push])
    (fun _ x _ z => (hS x).mp z.1) (by
      intro i hi
      obtain ⟨x,hx,tx⟩ := (hd i).mp hi
      refine ⟨x,fun y => ⟨fun ⟨hy,ty⟩ => ?_,fun eq => eq.symm ▸ And.intro hx tx⟩⟩
      rcases comparable H hv ((hS y).mp hy).1 ((hS x).mp hx).1 with (l|l)|l
      · have t := mono hy hx ty tx l
        exact (asymm H t t).elim
      · exact l
      · have t := mono hx hy tx ty l
        exact (asymm H t t).elim)
  refine ⟨d,od,f,g,?_,?_⟩
  · intro x hx xu
    obtain ⟨i,ti⟩ := prev x hx
    have xs := (hS x).mpr ⟨hx,xu⟩
    exact ⟨i,(e i x).mpr ⟨(hd i).mpr ⟨x,xs,ti⟩,xs,ti⟩⟩
  · intro i j x y b c
    obtain ⟨_,hx,ti⟩ := (e i x).mp b
    obtain ⟨_,hy,tj⟩ := (e j y).mp c
    refine ⟨?_,mono hx hy ti tj⟩
    intro ij
    rcases comparable H hv ((hS x).mp hx).1 ((hS y).mp hy).1 with (l|l)|l
    · exact l
    · subst y
      have eq := tailUnique H ti tj
      subst j
      exact (asymm H ij ij).elim
    · exact (asymm H ij (mono hy hx tj ti l)).elim

/-- An order type in the model, with the actual order isomorphism in the model.
The induction is on the internal ordinal, not an external well-founded relation. -/
theorem tailExists (H : ZF V) (u : V) {a : V} (ha : ord a) : ∃ d, tail u a d := by
  obtain ⟨b,hb⟩ := adjunction H a a
  obtain ⟨D,g⟩ := sep H b (fun v => ¬ ∃ d, tail u v d)
    (.imp (ex (tailF 2 1 0)) .bot) (fun _ => u)
    (by intro; simp only [sat,exS,tailS,push,Not])
  apply Classical.byContradiction
  intro h
  obtain ⟨v,hv,m⟩ := H.2.1 D (fun z => z a ((g a).mpr ⟨(hb a).mpr (.inr rfl),h⟩))
  obtain ⟨vb,bad'⟩ := (g v).mp hv
  have va := (hb v).mp vb
  have ov : ord v := va.elim (ordMember ha) (fun e => e.symm ▸ ha)
  exact bad' (tailStep H ov fun y hy => Classical.byContradiction fun n =>
    m y hy ((g y).mpr ⟨(hb y).mpr (.inl (subOfLe ha va y hy)),n⟩))
end IU4103
