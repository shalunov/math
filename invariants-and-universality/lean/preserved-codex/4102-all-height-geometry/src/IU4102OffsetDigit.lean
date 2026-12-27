import IU4102OffsetLocation
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetDigit (w L W A u i T d F₀ D k l x : V) : Prop :=
  ∃ b, rel L d l b ∧ (((¬ ∃ n, val F₀ n l) ∧ val A b x) ∨
    ∃ n r j, val F₀ n l ∧ Located w L W i D k n r j ∧ OffsetLift w L A u T r b D j x)

def offsetDigitF (w L W A u i T d F₀ D k l x : Nat) : F :=
  ex <| both (relF (L+1) (d+1) (l+1) 0) <|
    alt (both (.imp (ex (valF (F₀+2) 0 (l+2))) .bot) (valF (A+1) 0 (x+1))) <|
    ex <| ex <| ex <| both (valF (F₀+4) 2 (l+4)) <|
    both (locatedF (w+4) (L+4) (W+4) (i+4) (D+4) (k+4) 2 1 0)
      (offsetLiftF (w+4) (L+4) (A+4) (u+4) (T+4) 1 3 (D+4) 0 (x+4))

theorem offsetDigitS (s : Nat → V) (w L W A u i T d F₀ D k l x : Nat) :
    sat (offsetDigitF w L W A u i T d F₀ D k l x) s ↔
      OffsetDigit (s w) (s L) (s W) (s A) (s u) (s i) (s T) (s d) (s F₀) (s D) (s k) (s l) (s x) := by
  simp only [offsetDigitF,OffsetDigit,exS,andS,relS,orS,sat,Not,valS,locatedS,offsetLiftS,push]

def OffsetPath (w L W A u i T d F₀ D k y : V) : Prop :=
  fam y (el w) ∧ ∀ l x, val y l x ↔ l ∈ w ∧ OffsetDigit w L W A u i T d F₀ D k l x

def offsetPathF (w L W A u i T d F₀ D k y : Nat) : F :=
  both (rankFamF w y) <| .all <| .all <| iffF (valF (y+2) 1 0) <|
    both (.mem 1 (w+2))
      (offsetDigitF (w+2) (L+2) (W+2) (A+2) (u+2) (i+2) (T+2) (d+2) (F₀+2) (D+2) (k+2) 1 0)

theorem offsetPathS (s : Nat → V) (w L W A u i T d F₀ D k y : Nat) :
    sat (offsetPathF w L W A u i T d F₀ D k y) s ↔
      OffsetPath (s w) (s L) (s W) (s A) (s u) (s i) (s T) (s d) (s F₀) (s D) (s k) (s y) := by
  simp only [offsetPathF,OffsetPath,andS,rankFamS,sat,iffS,valS,offsetDigitS,push]

def OffsetPaths (w L W A u i T d F₀ m : V) : Prop :=
  ∀ D f k x, val m D f → val f k x → OffsetPath w L W A u i T d F₀ D k x

def offsetPathsF (w L W A u i T d F₀ m : Nat) : F :=
  .all <| .all <| .all <| .all <| .imp (valF (m+4) 3 2) <| .imp (valF 2 1 0) <|
    offsetPathF (w+4) (L+4) (W+4) (A+4) (u+4) (i+4) (T+4) (d+4) (F₀+4) 3 1 0

theorem offsetPathsS (s : Nat → V) (w L W A u i T d F₀ m : Nat) :
    sat (offsetPathsF w L W A u i T d F₀ m) s ↔
      OffsetPaths (s w) (s L) (s W) (s A) (s u) (s i) (s T) (s d) (s F₀) (s m) := by
  simp only [offsetPathsF,OffsetPaths,sat,valS,offsetPathS,push]

theorem FixedBank.makeOffsetDigit (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T d F₀ D k l : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T) (zx : sub Z X)
    (ia : i ∈ a) (li : lim i) (da : d ∈ a) (ld : lim d)
    (route : HighOffset w L u i d F₀) (dz : D ∈ Z) (kw : k ∈ w) (lw : l ∈ w) :
    ∃ b x, rel L d l b ∧ row C b x ∧
      ∀ y, OffsetDigit w L W A u i T d F₀ D k l y ↔ y = x := by
  obtain ⟨b,lb⟩ := (h.layout.omegaSlots d da ld l).mpr lw
  have ba : le b a := .inl (ha.1 d da b (ladderRankBelow lad lb))
  by_cases active : ∃ n, val F₀ n l
  · obtain ⟨n,nl⟩ := active
    obtain ⟨r,j,loc,nr,jw⟩ := h.obtainLocation H tw ia li (zx D dz) kw (typed route.slots nl).1
    obtain ⟨c,tc,cb⟩ := route.high n l r b nl nr lb
    obtain ⟨x,cx,ex'⟩ := h.offsetLift H hw ha lad tw hist (ladderRankBelow lad nr) tc cb ba dz jw
    refine ⟨b,x,lb,cx,fun y => ⟨?_,fun e =>
      ⟨b,lb,.inr ⟨n,r,j,nl,loc,(ex' y).mpr e⟩⟩⟩⟩
    rintro ⟨b',lb',⟨no,_⟩|⟨n',r',j',nl',loc',lft⟩⟩
    · exact (no ⟨n,nl⟩).elim
    · have en := route.injective n' n l nl' nl
      have eb := ladderRankUnique lad lb' lb
      subst n'; subst b'
      obtain ⟨er,ej⟩ := h.locationUnique H hw lad ia li (zx D dz) loc' loc
      subst r'; subst j'
      exact (ex' y).mp lft
  · obtain ⟨x,bx⟩ := total h.defaults ba
    refine ⟨b,x,lb,h.codes b x bx,fun y => ⟨?_,fun e => ⟨b,lb,.inl ⟨active,e.symm ▸ bx⟩⟩⟩⟩
    rintro ⟨b',lb',⟨_,by'⟩|⟨n,_,_,nl,_⟩⟩
    · exact unique h.defaults ((ladderRankUnique lad lb' lb) ▸ by') bx
    · exact (active ⟨n,nl⟩).elim

theorem FixedBank.makeOffsetPath (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T d F₀ D k : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T) (zx : sub Z X)
    (ia : i ∈ a) (li : lim i) (da : d ∈ a) (ld : lim d)
    (route : HighOffset w L u i d F₀) (dz : D ∈ Z) (kw : k ∈ w) :
    ∃ x, row C d x ∧ ∀ y, OffsetPath w L W A u i T d F₀ D k y ↔ y = x := by
  have test {l : V} (lw : l ∈ w) := h.makeOffsetDigit H hw ha lad tw hist zx ia li da ld route dz kw lw
  obtain ⟨x,gx,ex'⟩ := codedGraph (A := el w) (T := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (OffsetDigit w L W A u i T d F₀ D k)
    (offsetDigitF 2 3 4 5 6 7 8 9 10 11 12 1 0)
    (push w (push L (push W (push A (push u (push i (push T (push d (push F₀ (push D fun _ => k))))))))))
    (by intros; simp only [offsetDigitS,push]) (by
      intro l lw
      obtain ⟨_,v,_,_,e⟩ := test lw
      exact ⟨v,trivial,e⟩)
  refine ⟨x,(limitDiagramRow tw (.inl da) ld x).mpr ⟨?_,?_⟩,fun y =>
    ⟨fun p => graphValUnique H p.1 gx (fun l v => (p.2 l v).trans (ex' l v).symm),
      fun e => e.symm ▸ (show OffsetPath w L W A u i T d F₀ D k x from ⟨gx,ex'⟩)⟩⟩
  · have eq : el w = LadderDomain L d := funext fun l => propext (h.layout.omegaSlots d da ld l).symm
    exact eq ▸ gx
  · intro l b v lb lv
    obtain ⟨lw,digit⟩ := (ex' l v).mp lv
    obtain ⟨c,y,lc,cy,e⟩ := test lw
    exact (ladderRankUnique lad lc lb) ▸ ((e v).mp digit).symm ▸ cy

end IU4102.Native
