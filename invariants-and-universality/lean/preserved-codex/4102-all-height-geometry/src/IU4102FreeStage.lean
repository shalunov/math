import IU4102FreeRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FreeStage (w a L W u f S E' d z g e t X I b i D : V) : Prop :=
  (void b ∧ ∃ F₀, FreeReals w X I z g e F₀ ∧ FirstEntry w a L W i F₀ D) ∨
    (∃ c j, succ c b ∧ succ j i ∧ val f c j ∧ FreeMasks w a L W S E' d z t X I b c i j D) ∨
    (lim b ∧ ∃ K, FreeRoute w L u i K ∧ FreePaths w S X I b K z D)

def freeStageF (w a L W u f S E' d z g e t X I b i D : Nat) : F :=
  alt (both (voidF b) (ex (both (freeRealsF (w+1) (X+1) (I+1) (z+1) (g+1) (e+1) 0)
    (firstEntryF (w+1) (a+1) (L+1) (W+1) (i+1) 0 (D+1))))) <|
    alt (ex (ex (both (succF 1 (b+2)) (both (succF 0 (i+2)) (both (valF (f+2) 1 0)
      (freeMasksF (w+2) (a+2) (L+2) (W+2) (S+2) (E'+2) (d+2) (z+2) (t+2) (X+2) (I+2)
        (b+2) 1 (i+2) 0 (D+2)))))))
      (both (limF b) (ex (both (freeRouteF (w+1) (L+1) (u+1) (i+1) 0)
        (freePathsF (w+1) (S+1) (X+1) (I+1) (b+1) 0 (z+1) (D+1)))))

theorem freeStageS (s : Nat → V) (w a L W u f S E' d z g e t X I b i D : Nat) :
    sat (freeStageF w a L W u f S E' d z g e t X I b i D) s ↔
      FreeStage (s w) (s a) (s L) (s W) (s u) (s f) (s S) (s E') (s d) (s z) (s g) (s e) (s t) (s X) (s I) (s b) (s i) (s D) := by
  simp only [freeStageF,FreeStage,orS,andS,voidS,exS,freeRealsS,firstEntryS,succS,valS,freeMasksS,limS,freeRouteS,freePathsS,push]

theorem FixedBank.makeFreeStage (H : ZF V)
    {w a L W C E P A G K M X₀ B u v d f S C' E' Q' z g e X I b i : V}
    (h : FixedBank w a L C E W P A G K M X₀ B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L)
    (free : FreeLadder w a L u v d f S) (tw' : tower w d S C' E' Q')
    (zw : z ∈ w) (zz : void z) (tag : ReservedTag C' E' z g e)
    (sym : Letters w d S C' X I) (bi : val f b i) (t : V) :
    ∃ D, EntryFits w i D ∧ ∀ D', FreeStage w a L W u f S E' d z g e t X I b i D' ↔ D' = D := by
  obtain ⟨uv,va,da⟩ := free.bounds
  have ov := leOrd ha va
  have od := leOrd ha da
  have ord' := free.order
  have bd := (typed ord'.dom bi).1
  have ia := subOfLe ha va i (typed ord'.dom bi).2.1
  by_cases zb : void b
  · have zd : le z d := .inl ((emptyEq H zb zz) ▸ bd)
    obtain ⟨F₀,g₀,e₀⟩ := sym.makeReals H tw' zd zz tag
    obtain ⟨D,fit,ed⟩ := firstEntryExists H hw lad h.spaced h.words ia g₀
    refine ⟨D,fit,fun D' => ⟨?_,fun eq => .inl ⟨zb,F₀,(e₀ F₀).mpr rfl,(ed D').mpr eq⟩⟩⟩
    rintro (⟨_,F₁,h₁,ent⟩|⟨c,_,s,_⟩|⟨lb,_⟩)
    · exact (ed D').mp (((e₀ F₁).mp h₁) ▸ ent)
    · exact (zb c (succMem s)).elim
    · exact (lb.1 zb).elim
  by_cases next : ∃ c, succ c b
  · obtain ⟨c,sc⟩ := next
    obtain ⟨j,sj,cj⟩ := ord'.next H ov od uv bi sc
    obtain ⟨D,ed⟩ := makeFreeMasks H hw lad h.spaced h.words S E' d z t X I b c i j
    have mk := (ed D).mpr rfl
    refine ⟨D,⟨fun zi => (zi j (succMem sj)).elim,fun _ => mk.1,
      fun li => (li.2 ⟨j,sj⟩).elim⟩,fun D' => ⟨?_,fun eq =>
        .inr (.inl ⟨c,j,sc,sj,cj,(ed D').mpr eq⟩)⟩⟩
    rintro (⟨z',_⟩|⟨c',j',sc',sj',_,mk'⟩|⟨lb,_⟩)
    · exact (zb z').elim
    · have ec := succUniq H sc' sc
      have ej := succUniq H sj' sj
      subst c'; subst j'
      exact (ed D').mp mk'
    · exact (lb.2 ⟨c,sc⟩).elim
  · have lb : lim b := ⟨zb,next⟩
    have li := ord'.limit H ov od uv bi lb
    obtain ⟨K₀,rt,_⟩ := free.link b i bi lb
    obtain ⟨D,gd,ed⟩ := sym.makePaths H hw free.ladder' tw' (.inl bd) lb (rt.distinct H hw) zw
    refine ⟨D,⟨fun zi => (li.1 zi).elim,fun s => (li.2 s).elim,fun _ => gd⟩,
      fun D' => ⟨?_,fun eq => .inr (.inr ⟨lb,K₀,rt,(ed D').mpr eq⟩)⟩⟩
    rintro (⟨z',_⟩|⟨c,_,sc,_⟩|⟨_,K',rt',out⟩)
    · exact (zb z').elim
    · exact (next ⟨c,sc⟩).elim
    · exact (ed D').mp ((rt'.uniqueRoute H hw lad rt) ▸ out)

end IU4102.Native
