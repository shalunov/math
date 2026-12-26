import IU4103Splitting
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}
variable {A X Y O P I : V}
variable {o β κ γ : V}

def supported (f w o s x i h n : V) :=
  ∃ l y k, appendAt h i n l ∧ val s l y ∧ offer f w o i n x k ∧ (k ∈ x ↔ y = o)
def legalPlay (f w t o s x i h : V) := fits f w t o h x ∧
  ∀ j, j ∈ i → j ∉ t → ∀ l y, maps l j w → sub l h → val s l y → val h j y
def failed (f w t o r x i : V) :=
  i ∈ t ∧ ∃ j n y, succ i j ∧ val r i n ∧ val r j y ∧ ¬
    ∃ k, offer f w o i n x k ∧ (k ∈ x ↔ y = o)
def blocked (f w t o s x i h : V) :=
  i ∈ t ∧ maps h i w ∧ legalPlay f w t o s x i h ∧ ¬ ∃ n, n ∈ w ∧ supported f w o s x i h n
def obstruction (f w t o s x n : V) :=
  ∃ i h y p, atNode f n h y ∧ blocked f w t o s x i h ∧ atNode f y p i ∧ stem o x i p
def ask (f w t o s x i h n : V) :=
  (i ∈ t ∧ ((legalPlay f w t o s x i h ∧ firstOn w (supported f w o s x i h) n) ∨
    (¬ legalPlay f w t o s x i h ∧ n = i))) ∨ (i ∉ t ∧ val s h n)

def supportedF (f w o s x i h n : Nat) : F :=
  (ex (ex (ex (both (appendAtF (h+3) (i+3) (n+3) 2) (both (valF (s+3) 2 1) (both (offerF (f+3) (w+3) (o+3) (i+3) (n+3) (x+3) 0) (iffF (.mem 0 (x+3)) (.eq 1 (o+3)))))))))

theorem supportedS (env : Nat → V) (f w o s x i h n : Nat) :
    sat (supportedF f w o s x i h n) env ↔ supported (env f) (env w) (env o) (env s) (env x) (env i) (env h) (env n) := by
  simp only [supportedF,supported,exS,andS,appendAtS,valS,offerS,iffS,sat,push]

def legalPlayF (f w t o s x i h : Nat) : F :=
  (both (fitsF f w t o h x) (.all (.imp (.mem 0 (i+1)) (.imp (.imp (.mem 0 (t+1)) (.bot)) (.all (.all (.imp (mapsF 1 2 (w+3)) (.imp (subF 1 (h+3)) (.imp (valF (s+3) 1 0) (valF (h+3) 2 0))))))))))

theorem legalPlayS (env : Nat → V) (f w t o s x i h : Nat) :
    sat (legalPlayF f w t o s x i h) env ↔ legalPlay (env f) (env w) (env t) (env o) (env s) (env x) (env i) (env h) := by
  simp only [legalPlayF,legalPlay,Not,andS,fitsS,sat,mapsS,subS,valS,push]

def failedF (f w t o r x i : Nat) : F :=
  (both (.mem i t) (ex (ex (ex (both (succF (i+3) 2) (both (valF (r+3) (i+3) 1) (both (valF (r+3) 2 0) (.imp (ex (both (offerF (f+4) (w+4) (o+4) (i+4) 2 (x+4) 0) (iffF (.mem 0 (x+4)) (.eq 1 (o+4))))) (.bot)))))))))

theorem failedS (env : Nat → V) (f w t o r x i : Nat) :
    sat (failedF f w t o r x i) env ↔ failed (env f) (env w) (env t) (env o) (env r) (env x) (env i) := by
  simp only [failedF,failed,Not,andS,sat,exS,succS,valS,offerS,iffS,push]

def blockedF (f w t o s x i h : Nat) : F :=
  (both (.mem i t) (both (mapsF h i w) (both (legalPlayF f w t o s x i h) (.imp (ex (both (.mem 0 (w+1)) (supportedF (f+1) (w+1) (o+1) (s+1) (x+1) (i+1) (h+1) 0))) (.bot)))))

theorem blockedS (env : Nat → V) (f w t o s x i h : Nat) :
    sat (blockedF f w t o s x i h) env ↔ blocked (env f) (env w) (env t) (env o) (env s) (env x) (env i) (env h) := by
  simp only [blockedF,blocked,Not,andS,sat,mapsS,legalPlayS,exS,supportedS,push]

def obstructionF (f w t o s x n : Nat) : F :=
  (ex (ex (ex (ex (both (atNodeF (f+4) (n+4) 2 1) (both (blockedF (f+4) (w+4) (t+4) (o+4) (s+4) (x+4) 3 2) (both (atNodeF (f+4) 1 0 3) (stemF (o+4) (x+4) 3 0))))))))

theorem obstructionS (env : Nat → V) (f w t o s x n : Nat) :
    sat (obstructionF f w t o s x n) env ↔ obstruction (env f) (env w) (env t) (env o) (env s) (env x) (env n) := by
  simp only [obstructionF,obstruction,exS,andS,atNodeS,blockedS,stemS,push]

def askF (f w t o s x i h n : Nat) : F :=
  (alt (both (.mem i t) (alt (both (legalPlayF f w t o s x i h) (both (.mem n w) (both (supportedF f w o s x i h n) (.all (.imp (.mem 0 (n+1)) (.imp (supportedF (f+1) (w+1) (o+1) (s+1) (x+1) (i+1) (h+1) 0) (.bot))))))) (both (.imp (legalPlayF f w t o s x i h) (.bot)) (.eq n i)))) (both (.imp (.mem i t) (.bot)) (valF s h n)))

theorem askS (env : Nat → V) (f w t o s x i h n : Nat) :
    sat (askF f w t o s x i h n) env ↔ ask (env f) (env w) (env t) (env o) (env s) (env x) (env i) (env h) (env n) := by
  simp only [askF,ask,firstOn,Not,orS,andS,sat,legalPlayS,supportedS,valS,push]


theorem askFn (H : ZF V) (hw : omega w) (gs : strategy w s)
    (u : ¬ ∃ i h, blocked f w t o s x i h) : stepFn (ask f w t o s x) w w := by
  intro i iw h gh
  by_cases it : i ∈ t
  · by_cases live : legalPlay f w t o s x i h
    case neg =>
      exact ⟨i,iw,fun _ _ => ⟨fun e => e.elim
        (fun u => u.2.elim (fun p => (live p.1).elim) And.right)
        (fun p => (p.1 it).elim), fun q => .inl ⟨it,.inr ⟨live,q⟩⟩⟩⟩
    have yes : ∃ k, k ∈ w ∧ supported f w o s x i h k :=
      Classical.byContradiction fun n' => u ⟨i,h,it,gh,live,n'⟩
    obtain ⟨k,v⟩ := firstExists H (omegaOrd H hw) (supported f w o s x i h)
      (supportedF 1 2 3 4 5 6 7 0) (push f (push w (push o (push s (push x (push i (fun _ => h))))))) (by intro; simp only [supportedS,push]) yes
    exact ⟨k,v.1,fun _ _ => ⟨fun e => e.elim (fun p =>
      p.2.elim (fun a => firstUnique H (omegaOrd H hw) a.2 v) (fun n => (n.1 live).elim))
      (fun p => (p.1 it).elim),fun q => .inl ⟨it,.inl ⟨live,q.symm ▸ v⟩⟩⟩⟩
  · obtain ⟨k,v⟩ := total gs (show history w h from ⟨i,iw,gh⟩)
    exact ⟨k,(typed gs v).2,fun _ _ => ⟨fun e => e.elim (fun p => (it p.1).elim)
      (fun p => unique gs p.2 v),fun q => .inr ⟨it,q.symm ▸ v⟩⟩⟩

theorem askObeys (H : ZF V) (gs : strategy w s) (p : follows (ask f w t o s x) w r) :
    obey w t s r False := by
  intro i iw n' h g hr y v
  obtain ⟨k,q⟩ := total p.1 iw
  rcases p.2 i iw h (pastEq H p.1 g hr) k q with ⟨it,_⟩|⟨_,v'⟩
  · exact (n'.mp it).elim
  · exact unique gs v' v ▸ q

theorem askFits (H : ZF V) (hw : omega w) (trn : turns w t) (gs : strategy w s)
    (p : follows (ask f w t o s x) w r) : fits f w t o r x := by
  have ow := omegaOrd H hw
  have none : ¬ ∃ i, i ∈ w ∧ failed f w t o r x i := by
    intro bad'
    obtain ⟨i,iw,⟨it,j,k,y,sj,vk,vy,no⟩,first⟩ := firstExists H ow
      (failed f w t o r x) (failedF 1 2 3 4 5 6 0) (push f (push w (push t (push o (push r (fun _ => x))))))
      (by intro; simp only [failedS,push]) bad'
    apply no
    have jw := (typed p.1 vy).1
    obtain ⟨h,hp⟩ := pastExists H r i
    have g := pastMaps p.1 ((omegaOrd H hw).1 _ iw) hp
    have live : legalPlay f w t o s x i h := by
      constructor
      · intro m n a b mt sn va vb
        exact Classical.byContradiction fun no' =>
          first m (typed g va).1 ⟨mt,n,a,b,sn,valSub (pastSub hp) va,valSub (pastSub hp) vb,no'⟩
      · intro m mi mt l b gm lh vb
        exact (valPast hp).mpr ⟨mi,askObeys H gs p m (ow.1 i iw m mi)
          ⟨mt,fun b => b.elim⟩ l gm (subTrans lh (pastSub hp)) b vb⟩
    rcases p.2 i iw h hp k vk with ⟨_,⟨_,_,⟨l,u,c,e,v,ofr,a'⟩,_⟩|⟨n,_⟩⟩|⟨n',_⟩
    · have gl := appendMaps H g sj (typed p.1 vk).2 e
      have lr : sub l r := by
        intro b bl
        rcases (e b).mp bl with bh|q
        · exact pastSub hp _ bh
        · obtain ⟨m,mr,mk⟩ := vk
          exact pairEq H mk q ▸ mr
      have eq := unique p.1 vy (askObeys H gs p j jw
        ⟨fun jt => ((trn.2 i iw).2 j sj).mp jt it,fun b => b.elim⟩ l gl lr u v)
      exact ⟨c,ofr,eq.symm ▸ a'⟩
    · exact (n live).elim
    · exact (n' it).elim
  intro i j n y it sj vn vy
  exact Classical.byContradiction fun no =>
    none ⟨i,trn.1 _ it,it,j,n,y,sj,vn,vy,no⟩

theorem blockedExists (H : ZF V) (hw : omega w) (trn : turns w t) (gs : strategy w s)
    (win : ∀ r, maps r w w → obey w t s r False → ¬ queryWin f w t o U r)
    (xu : x ∈ U) : ∃ i h, blocked f w t o s x i h := by
  apply Classical.byContradiction
  intro n'
  obtain ⟨r,g,p⟩ := play H (omegaOrd H hw) (ask f w t o s x) (askF 3 4 5 6 7 8 2 1 0)
    (push f (push w (push t (push o (push s (fun _ => x)))))) (by intros; simp only [askS,push]) (askFn H hw gs n')
  exact win r g (askObeys H gs ⟨g,p⟩) ⟨x,xu,askFits H hw trn gs ⟨g,p⟩⟩

end IU4103
