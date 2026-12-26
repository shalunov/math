import IU844Miss

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w n m a b c X Y Z f g : M}
set_option maxHeartbeats 16700000
set_option maxRecDepth 5600

def FiniteIn (w X : M) : Prop := ∃ i, i ∈ᵐ w ∧ Equip i X

theorem Equip.inverse (h : Equip X Y) (zf : ZF M) : Equip Y X := by
  obtain ⟨p,hp,ip⟩ := h
  let R := fun a b => App p b a
  have d : Internal₂ R := fun ha hb => FO.app (FO.const p) hb ha
  have total : ∀ a, a ∈ᵐ Y → ∃! b, R a b := by
    intro a ha
    obtain ⟨b,_,app⟩ := hp.2 a ha
    exact ⟨b,app,fun c hc => ip c b a hc app⟩
  obtain ⟨r,hr,read⟩ := zf.graphOf R Y d total
  refine ⟨r,⟨⟨hr,fun a b _ app => hp.1.1.domain ((read a b).1 app).2⟩,?_⟩,?_⟩
  · intro b hb
    obtain ⟨a,app⟩ := hp.1.1.total hb
    have hy := hp.1.2 b a hb app
    exact ⟨a,hy,(read a b).2 ⟨hy,app⟩⟩
  · intro a b k ak bk
    exact hp.1.1.unique ((read a k).1 ak).2 ((read b k).1 bk).2

theorem Maps.compose {B : M} (mf : Maps f X Y) (mg : Maps g Y B) (zf : ZF M) :
    ∃ h, Maps h X B ∧ ∀ x y z, App f x y → App g y z → App h x z := by
  let R := fun x z => ∃ y, App f x y ∧ App g y z
  have d : Internal₂ R := by
    intro α x z hx hz
    unfold R
    inside
  have t : ∀ x, x ∈ᵐ X → ∃! z, R x z := by
    intro x hx
    obtain ⟨y,xy⟩ := mf.1.total hx
    obtain ⟨z,yz⟩ := mg.1.total (mf.2 x y hx xy)
    refine ⟨z,⟨y,xy,yz⟩,?_⟩
    rintro a ⟨b,xb,ba⟩
    obtain rfl := mf.1.unique xy xb
    exact mg.1.unique ba yz
  obtain ⟨h,gh,r⟩ := zf.graphOf R X d t
  refine ⟨h,⟨gh,?_⟩,fun x y z xy yz => (r x z).2 ⟨mf.1.domain xy,y,xy,yz⟩⟩
  intro x z _ app
  obtain ⟨_,y,_,yz⟩ := (r x z).1 app
  exact mg.2 y z (mg.1.domain yz) yz

theorem Injection.trans (p : Injection X Y) (q : Injection Y Z) (zf : ZF M) :
    Injection X Z := by
  obtain ⟨a,ma,ia⟩ := p
  obtain ⟨b,mb,ib⟩ := q
  obtain ⟨h,mh,comp⟩ := ma.compose mb zf
  refine ⟨h,mh,?_⟩
  intro x y z xz yz
  obtain ⟨i,xi⟩ := ma.1.total (mh.1.domain xz)
  obtain ⟨j,yj⟩ := ma.1.total (mh.1.domain yz)
  obtain ⟨u,iu⟩ := mb.1.total (ma.2 x i (ma.1.domain xi) xi)
  obtain ⟨v,jv⟩ := mb.1.total (ma.2 y j (ma.1.domain yj) yj)
  obtain rfl := mh.1.unique xz (comp x i u xi iu)
  obtain rfl := mh.1.unique yz (comp y j v yj jv)
  obtain rfl := ib i j z iu jv
  exact ia x y i xi yj

theorem Equip.embeds (h : Equip X Y) : Injection X Y := by
  obtain ⟨e,he,inj⟩ := h
  exact ⟨e,he.1,inj⟩

theorem Sub.embeds (h : Sub X Y) (zf : ZF M) : Injection X Y := by
  obtain ⟨f,mf,inj⟩ := (zf.equipSelf X).embeds
  exact ⟨f,mf.widen h,inj⟩

theorem FO.inj : Internal₂ (M := M) Injection := by
  intro α x y hx hy
  unfold Injection InjectiveGraph
  repeat' first | apply FO.maps | in_step

theorem FO.finite (w : M) : Internal₁ (FiniteIn w) := by
  intro α x hx
  unfold FiniteIn
  repeat' first | apply FO.equip | in_step

theorem Injection.finite (h : Injection X n) (zf : ZF M) (hw : Omega w)
    (hn : n ∈ᵐ w) : FiniteIn w X := by
  let P := fun i => ∀ U, Injection U i → FiniteIn w U
  have d : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    repeat' first | apply FO.inj | apply FO.finite | in_step
  refine zf.indWithin hw P d ?_ ?_ n hn X h
  · rintro z hz ez U ⟨p,hp,_⟩
    refine ⟨z,hz,emptyEquip ez ?_⟩
    intro x hx
    obtain ⟨y,hy⟩ := hp.1.total hx
    exact ez y (hp.2 x y hx hy)
  · rintro i j _ _ sj ih U ⟨p,hp,ip⟩
    by_cases hit : ∃ x, App p x i
    · obtain ⟨x,px⟩ := hit
      obtain ⟨V,hV⟩ := zf.sep (fun y => ¬ y = x) U (by inside)
      have sub : Sub V U := fun y hy => ((hV y).1 hy).1
      obtain ⟨q,gq,eq⟩ := zf.restrict hp.1 sub
      have mq : Maps q V i := by
        refine ⟨gq,?_⟩
        intro y v hy app
        have yv := (eq y hy v).1 app
        rcases (sj v).1 (hp.2 y v (sub y hy) yv) with g|rfl
        · exact g
        · exact absurd (ip y x v yv px) ((hV y).1 hy).2
      have iq : InjectiveGraph q := fun y t v a b => ip y t v
        ((eq y (gq.domain a) v).1 a) ((eq t (gq.domain b) v).1 b)
      obtain ⟨k,hk,ek⟩ := ih V ⟨q,mq,iq⟩
      obtain ⟨l,sl,hl⟩ := hw.1.2 k hk
      have nx : ¬ x ∈ᵐ V := fun e => ((hV x).1 e).2 rfl
      refine ⟨l,hl,ek.extend zf sl nx ?_⟩
      intro y
      by_cases e : y = x
      · subst y
        exact iff_of_true (hp.1.domain px) (.inr rfl)
      · simp only [hV y,e,not_false_eq_true,and_true,or_false]
    · refine ih U ⟨p,⟨hp.1,?_⟩,ip⟩
      intro x y hx app
      exact ((sj y).1 (hp.2 x y hx app)).resolve_right (fun e => hit ⟨x,e ▸ app⟩)

theorem finiteBelow (zf : ZF M) (hw : Omega w) (fy : FiniteIn w Y) (h : Injection X Y) :
    FiniteIn w X := by
  obtain ⟨i,hi,ei⟩ := fy
  exact (h.trans (ei.inverse zf).embeds zf).finite zf hw hi

theorem ZF.finiteChoice (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w)
    {R : M → M → Prop} (dR : Internal₂ R)
    (t : ∀ i, i ∈ᵐ n → ∃ x, R i x) :
    ∃ f, Graph f n ∧ ∀ i x, App f i x → R i x := by
  let P := fun j => Sub j n → ∃ f, Graph f j ∧ ∀ i x, App f i x → R i x
  have dp : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P Sub
    repeat' first | apply dR | apply FO.graph | in_step
  refine zf.inductionOn hw P dp ?_ ?_ n hn (.refl _)
  · intro z e _
    exact ⟨z,⟨fun a h => absurd h (e _),fun a h => absurd h (e _)⟩,
      fun _ _ h => absurd h.choose_spec.1 (e _)⟩
  · intro i j _ sj ih sub
    obtain ⟨f,gf,rf⟩ := ih (sj.sub.trans sub)
    obtain ⟨v,rv⟩ := t i (sub i sj.mem)
    obtain ⟨K,hK⟩ := zf.collect (App f) i (by exact FO.app (FO.const f) (FO.proj _) (FO.proj _)) gf.2
    obtain ⟨B,hB⟩ := zf.adjoin K v
    have mf : Maps f i B := ⟨gf,fun a y ai app => (hB y).2 (.inl ((hK y).2 ⟨a,ai,app⟩))⟩
    obtain ⟨g,mg,eq,gv⟩ := zf.append mf sj ((hB v).2 (.inr rfl))
    refine ⟨g,mg.1,?_⟩
    intro a x app
    rcases (sj a).1 (mg.1.domain app) with ai|rfl
    · exact rf _ _ ((eq a ai x).1 app)
    · exact mg.1.unique gv app ▸ rv

end IU844
