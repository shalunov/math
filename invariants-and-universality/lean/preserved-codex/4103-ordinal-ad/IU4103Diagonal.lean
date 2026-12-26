import IU4103Unused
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

def assign (w t d z o f g κ u i h r : V) :=
  (∃ b s, player w f g i b s ∧ selectDuel w t b d z o s h g κ r) ∨
  ((¬ ∃ b s, player w f g i b s) ∧ r = u)
def diagonal (w f g J r : V) := ∃ i b s, player w f g i b s ∧ b ≠ w ∧ val J i r

def assignF (w t d z o f g κ u i h r : Nat) : F :=
  (alt (ex (ex (both (playerF (w+2) (f+2) (g+2) (i+2) 1 0) (selectDuelF (w+2) (t+2) 1 (d+2) (z+2) (o+2) 0 (h+2) (g+2) (κ+2) (r+2))))) (both (.imp (ex (ex (playerF (w+2) (f+2) (g+2) (i+2) 1 0))) (.bot)) (.eq r u)))

theorem assignS (env : Nat → V) (w t d z o f g κ u i h r : Nat) :
    sat (assignF w t d z o f g κ u i h r) env ↔ assign (env w) (env t) (env d) (env z) (env o) (env f) (env g) (env κ) (env u) (env i) (env h) (env r) := by
  simp only [assignF,assign,Not,orS,exS,andS,playerS,selectDuelS,sat,push]

def diagonalF (w f g J r : Nat) : F :=
  (ex (ex (ex (both (playerF (w+3) (f+3) (g+3) 2 1 0) (both (.imp (.eq 1 (w+3)) (.bot)) (valF (J+3) 2 (r+3)))))))

theorem diagonalS (env : Nat → V) (w f g J r : Nat) :
    sat (diagonalF w f g J r) env ↔ diagonal (env w) (env f) (env g) (env J) (env r) := by
  simp only [diagonalF,diagonal,Ne,Not,exS,andS,playerS,sat,valS,push]


theorem diagonalPlay (H : ZF V) (a' : Board w t d z o) (m : Ranked w f B g X κ)
    (space : ∀ r, r ∈ R ↔ maps r w w) :
    ∃ J, maps J κ R ∧ ∀ i, i ∈ κ → ∀ b s, player w f g i b s →
      ∀ r, val J i r → maps r w w ∧ obey w t s r (b = w) ∧
        ∀ j, j ∈ i → ¬ val J j r := by
  have ow := omegaOrd H a'.nat
  obtain ⟨_,u,hu,_⟩ := initialTail H ow a'.nil
  have ur := (space u).mpr (graphWiden hu (fun _ m' => m'.1))
  have fn : stepFn (assign w t d z o f g κ u) κ R := by
    intro i ik h gh
    by_cases yes : ∃ b s, player w f g i b s
    · obtain ⟨b,s,p⟩ := yes
      obtain ⟨r,l,gm⟩ := selectExists H a' m ik gh p.1 b
      refine ⟨r,(space r).mpr gm,fun q _ => ⟨?_,fun e => .inl ⟨b,s,p,e.symm ▸ l⟩⟩⟩
      rintro (⟨c,y,q',v⟩|⟨no,_⟩)
      · obtain ⟨rfl,rfl⟩ := playerUnique H a'.nat m p q'
        exact selectUnique H a' m p.1 v l
      · exact (no ⟨b,s,p⟩).elim
    · refine ⟨u,ur,fun q _ => ⟨?_,fun e => .inr ⟨yes,e⟩⟩⟩
      rintro (⟨b,s,p,_⟩|⟨_,e⟩)
      · exact (yes ⟨b,s,p⟩).elim
      · exact e
  obtain ⟨J,jm,act⟩ := play H m.bound _ (assignF 3 4 5 6 7 8 9 10 11 2 1 0)
    (push w (push t (push d (push z (push o (push f (push g (push κ (fun _ => u))))))))) (by intros; simp only [assignS,push]) fn
  refine ⟨J,jm,?_⟩
  intro i ik b s p r v
  obtain ⟨h,hp⟩ := pastExists H J i
  rcases act i ik h hp r v with ⟨c,q,p',n,_,_,_,_,e⟩|⟨no,_⟩
  · obtain ⟨rfl,rfl⟩ := playerUnique H a'.nat m p p'
    exact ⟨e.1,duelObeys H p.1 e,fun j ji l => n ⟨j,(valPast hp).mpr ⟨ji,l⟩⟩⟩
  · exact (no ⟨b,s,p⟩).elim

theorem boardExists (H : ZF V) (hw : omega w) (ad : AD w) :
    ∃ t d z o, Board w t d z o := by
  obtain ⟨z,zw,vz⟩ := hw.1.1
  obtain ⟨o,ow,so⟩ := hw.1.2 z zw
  obtain ⟨t,_,trn,_⟩ := ad z (fun r rz => (vz r rz).elim)
  obtain ⟨d,e⟩ := evenMap H hw trn
  exact ⟨t,d,z,o,hw,trn,e,zw,ow,vz,fun q => vz _ (q.symm ▸ succMem so)⟩

theorem cantWellOrder (H : ZF V) (hw : omega w) (ad : AD w)
    (pow : ∀ x, x ∈ X ↔ sub x w) : ¬ wellOrderable X := by
  intro wo
  obtain ⟨t,d,z,o,a'⟩ := boardExists H hw ad
  obtain ⟨f,B,gm,l⟩ := enumerateNodes H hw a'.turn
  obtain ⟨κ,ok,⟨g,gr,inj⟩,min'⟩ := leastRank H wo
  have m : Ranked w f B g X κ := ⟨gm,l,pow,gr,inj,ok,min'⟩
  obtain ⟨R,space⟩ := graphSpace H w w
  obtain ⟨J,jm,res⟩ := diagonalPlay H a' m space
  obtain ⟨A,pay⟩ := sep H R (diagonal w f g J) (diagonalF 1 2 3 4 0)
    (push w (push f (push g (fun _ => J)))) (by intro; simp only [diagonalS,push])
  obtain ⟨t',s,trn,gs,win⟩ := ad A (fun r ra => (space r).mp ((pay r).mp ra).1)
  have eq := turnsEq H hw trn a'.turn
  subst t'
  rcases win with yes|no
  · obtain ⟨i,ik,p⟩ := playerIndex H m gs (.inl rfl)
    obtain ⟨r,v⟩ := total jm ik
    obtain ⟨r',u,n⟩ := res i ik w s p r v
    have ra := yes r r' (fun k kw l' => u k kw (iff_of_true (l'.mpr trivial) rfl))
    obtain ⟨_,j,b,s',q,bw,v'⟩ := (pay r).mp ra
    have jk := (typed jm v').1
    rcases comparable H ok ik jk with (k|k)|k
    · exact (res j jk b s' q r v').2.2 i k v
    · subst j
      exact bw (playerUnique H hw m q p).1
    · exact n j k v'
  · obtain ⟨i,ik,p⟩ := playerIndex H m gs (.inr a'.nil)
    obtain ⟨r,v⟩ := total jm ik
    obtain ⟨r',u,_⟩ := res i ik z s p r v
    have zw : z ≠ w := fun eq' => a'.nil z (eq'.symm ▸ a'.zero)
    have nr := no r r' (fun k kw l' => u k kw ⟨fun h => (l'.mp h).elim,fun e => (zw e).elim⟩)
    exact nr ((pay r).mpr ⟨(space r).mpr r',i,z,s,p,zw,v⟩)
end IU4103
