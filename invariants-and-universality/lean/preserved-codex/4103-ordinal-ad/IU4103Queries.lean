import IU4103Diagonal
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

/-- A move codes a common stem p of length k followed by a binary fork.
At turn i the stem has to cover all positions below i. Earlier moves and
the current fork all have to admit a common branch from U. -/
def agreesBelow (i x y : V) := ∀ j, j ∈ i → (j ∈ x ↔ j ∈ y)
def stem (o x k p : V) := ∀ j, j ∈ k → (j ∈ x ↔ val p j o)
def offer (f w o i n x k : V) := k ∈ w ∧ le i k ∧ ∃ p, atNode f n p k ∧ maps p k w ∧ stem o x k p
def fits (f w t o r v : V) := ∀ i j n y, i ∈ t → succ i j → val r i n → val r j y →
    ∃ k, offer f w o i n v k ∧ (k ∈ v ↔ y = o)
def queryWin (f w t o U r : V) := ∃ v, v ∈ U ∧ fits f w t o r v
def accepts (f h i v : V) :=
  ∃ j n p k, succ j i ∧ val h j n ∧ atNode f n p k ∧ k ∈ v
def fixedReply (f t z o s v i h y : V) := (i ∈ t ∧ val s h y) ∨
  i ∉ t ∧ ((accepts f h i v ∧ y = o) ∨ (¬ accepts f h i v ∧ y = z))
def realizes (f w t d z o s U x v : V) :=
  v ∈ U ∧ ∃ r, duel w t w d z o s x r ∧ fits f w t o r v

def stemF (o x k p : Nat) : F :=
  (.all (.imp (.mem 0 (k+1)) (iffF (.mem 0 (x+1)) (valF (p+1) 0 (o+1)))))

theorem stemS (env : Nat → V) (o x k p : Nat) :
    sat (stemF o x k p) env ↔ stem (env o) (env x) (env k) (env p) := by
  simp only [stemF,stem,sat,iffS,valS,push]

def offerF (f w o i n x k : Nat) : F :=
  (both (.mem k w) (both (alt (.mem i k) (.eq i k)) (ex (both (atNodeF (f+1) (n+1) 0 (k+1)) (both (mapsF 0 (k+1) (w+1)) (stemF (o+1) (x+1) (k+1) 0))))))

theorem offerS (env : Nat → V) (f w o i n x k : Nat) :
    sat (offerF f w o i n x k) env ↔ offer (env f) (env w) (env o) (env i) (env n) (env x) (env k) := by
  simp only [offerF,offer,le,andS,orS,sat,exS,atNodeS,mapsS,stemS,push]

def fitsF (f w t o r v : Nat) : F :=
  (.all (.all (.all (.all (.imp (.mem 3 (t+4)) (.imp (succF 3 2) (.imp (valF (r+4) 3 1) (.imp (valF (r+4) 2 0) (ex (both (offerF (f+5) (w+5) (o+5) 4 2 (v+5) 0) (iffF (.mem 0 (v+5)) (.eq 1 (o+5)))))))))))))

theorem fitsS (env : Nat → V) (f w t o r v : Nat) :
    sat (fitsF f w t o r v) env ↔ fits (env f) (env w) (env t) (env o) (env r) (env v) := by
  simp only [fitsF,fits,sat,succS,valS,exS,andS,offerS,iffS,push]

def queryWinF (f w t o U r : Nat) : F :=
  (ex (both (.mem 0 (U+1)) (fitsF (f+1) (w+1) (t+1) (o+1) (r+1) 0)))

theorem queryWinS (env : Nat → V) (f w t o U r : Nat) :
    sat (queryWinF f w t o U r) env ↔ queryWin (env f) (env w) (env t) (env o) (env U) (env r) := by
  simp only [queryWinF,queryWin,exS,andS,sat,fitsS,push]

def realizesF (f w t d z o s U x v : Nat) : F :=
  (both (.mem v U) (ex (both (duelF (w+1) (t+1) (w+1) (d+1) (z+1) (o+1) (s+1) (x+1) 0) (fitsF (f+1) (w+1) (t+1) (o+1) 0 (v+1)))))

theorem realizesS (env : Nat → V) (f w t d z o s U x v : Nat) :
    sat (realizesF f w t d z o s U x v) env ↔ realizes (env f) (env w) (env t) (env d) (env z) (env o) (env s) (env U) (env x) (env v) := by
  simp only [realizesF,realizes,andS,sat,exS,duelS,fitsS,push]


theorem fixedFn (a' : Board w t d z o) (gs : strategy w s) (v : V) :
    stepFn (fixedReply f t z o s v) w w := by
  intro i iw h gh
  by_cases mine : i ∈ t
  · obtain ⟨y,l⟩ := total gs (show history w h from ⟨i,iw,gh⟩)
    exact ⟨y,(typed gs l).2,fun _ _ => ⟨fun u => u.elim (fun a => unique gs a.2 l)
      (fun a => (a.1 mine).elim),fun e => .inl ⟨mine,e.symm ▸ l⟩⟩⟩
  by_cases bit : accepts f h i v
  · exact ⟨o,a'.one,fun _ _ => ⟨fun l => l.elim (fun u => (mine u.1).elim)
      (fun u => u.2.elim And.right (fun j => (j.1 bit).elim)),
      fun e => .inr ⟨mine,.inl ⟨bit,e⟩⟩⟩⟩
  · exact ⟨z,a'.zero,fun _ _ => ⟨fun l => l.elim (fun u => (mine u.1).elim)
      (fun u => u.2.elim (fun j => (bit j.1).elim) And.right),
      fun e => .inr ⟨mine,.inr ⟨bit,e⟩⟩⟩⟩

theorem followsFixed (H : ZF V) (a' : Board w t d z o) (g : maps f w B)
    (p : duel w t w d z o s x r) (u : fits f w t o r v) :
    follows (fixedReply f t z o s v) w r := by
  refine ⟨p.1,?_⟩
  intro i iw h hp y vy
  rcases p.2 i iw h hp y vy with ⟨b,l⟩|⟨b,l⟩
  · exact .inl ⟨b.mpr rfl,l⟩
  have nt : i ∉ t := fun it => b (iff_of_true it rfl)
  refine .inr ⟨nt,?_⟩
  rcases natCases H a'.nat i iw with vi|⟨j,jw,sj⟩
  · exact (nt ((a'.turn.2 i iw).1 vi)).elim
  have jt : j ∈ t := Classical.byContradiction fun n => nt (((a'.turn.2 j jw).2 i sj).mpr n)
  obtain ⟨n,vn⟩ := total p.1 jw
  obtain ⟨k,⟨_,_,a,q,_⟩,eq⟩ := u j i n y jt sj vn vy
  rcases l with ⟨_,e⟩|⟨_,e⟩
  · exact .inl ⟨⟨j,n,a,k,sj,(valPast hp).mpr ⟨succMem sj,vn⟩,q,eq.mpr e⟩,e⟩
  · refine .inr ⟨?_,e⟩
    rintro ⟨l,n',a₁,k',sl,v',q',kv⟩
    have lj := predEq H sl sj
    subst l
    have ne := unique p.1 (valSub (pastSub hp) v') vn
    subst n'
    have qk := (atNodeInj g q' q).2
    exact a'.diff (e.symm.trans (eq.mp (qk ▸ kv)))
end IU4103
