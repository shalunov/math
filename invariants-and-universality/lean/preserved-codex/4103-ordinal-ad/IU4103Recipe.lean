import IU4103Limit
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]
variable {a b c d e f g h i j k l m n p q r s t u' v w x y z : V}
variable {Q θ R C D J U S T Z W B : V}

set_option maxHeartbeats 1000000

def entry (w a θ A t C j : V) :=
  ∃ x, x ∈ A ∧ record w a θ x ∧ rule x t C j
def pool (Q a θ R C t J : V) := ∀ j, j ∈ J ↔ competing Q a θ R C t j
def bank (J t l θ w B : V) := indexed B w ∧
  ∀ n U, val B n U ↔ n ∈ w ∧ running J t l θ n U
def stageRow (w a θ A t C b e B n f : V) :=
  ∃ U y D, val B n U ∧ cofinalAt e t b n y ∧ y ∈ t ∧ capList w θ a D ∧
    adds C D U b ∧ entry w a θ A y D f
def rows (w a θ A t C b e B W : V) := indexed W w ∧
  ∀ n f, val W n f ↔ n ∈ w ∧ stageRow w a θ A t C b e B n f
def raised (J θ t h j : V) := ∀ i y, val j i y ↔ i ∈ θ ∧ raise J t h i y
def merged (W θ t b h j : V) := ∀ i y, val j i y ↔ i ∈ θ ∧ combined h W b t i y

/-- A record contains a whole vector, never a list of witnessing vectors.
The only reads of the recursion table are at b < t and at cofinal y < t. -/
def recipe (w a θ R Q e l A t C j : V) :=
  (void t ∧ ∀ i, i ∈ θ → val j i t) ∨
  ∃ b J h, b ∈ t ∧ pool Q a θ R C t J ∧ entry w a θ A b C h ∧
    ((succ b t ∧ raised J θ t h j) ∨
     (lim t ∧ lastBase t b ∧ ∃ B W, bank J t l θ w B ∧
       rows w a θ A t C b e B W ∧ merged W θ t b h j))

def criterion (w a θ R Q e l A x : V) :=
  ∃ t C j, rule x t C j ∧ recipe w a θ R Q e l A t C j

def voidF (t : Nat) : F :=
  (.all (.imp (.mem 0 (t+1)) (.bot)))

theorem voidS (env : Nat → V) (t : Nat) :
    sat (voidF t) env ↔ void (env t) := by
  simp only [voidF,void,Not,sat,push]

def limF (t : Nat) : F :=
  (both (.imp (voidF t) (.bot)) (.imp (ex (succF 0 (t+1))) (.bot)))

theorem limS (env : Nat → V) (t : Nat) :
    sat (limF t) env ↔ lim (env t) := by
  simp only [limF,lim,Not,andS,sat,voidS,exS,succS,push]

def addsF (C D U b : Nat) : F :=
  (.all (.all (iffF (valF (D+2) 1 0) (alt (valF (C+2) 1 0) (both (.eq 1 (U+2)) (.eq 0 (b+2)))))))

theorem addsS (env : Nat → V) (C D U b : Nat) :
    sat (addsF C D U b) env ↔ adds (env C) (env D) (env U) (env b) := by
  simp only [addsF,adds,sat,iffS,valS,orS,andS,push]

def entryF (w a θ A t C j : Nat) : F :=
  (ex (both (.mem 0 (A+1)) (both (recordF (w+1) (a+1) (θ+1) 0) (ruleF 0 (t+1) (C+1) (j+1)))))

theorem entryS (env : Nat → V) (w a θ A t C j : Nat) :
    sat (entryF w a θ A t C j) env ↔ entry (env w) (env a) (env θ) (env A) (env t) (env C) (env j) := by
  simp only [entryF,entry,exS,andS,sat,recordS,ruleS,push]

def poolF (Q a θ R C t J : Nat) : F :=
  (.all (iffF (.mem 0 (J+1)) (competingF (Q+1) (a+1) (θ+1) (R+1) (C+1) (t+1) 0)))

theorem poolS (env : Nat → V) (Q a θ R C t J : Nat) :
    sat (poolF Q a θ R C t J) env ↔ pool (env Q) (env a) (env θ) (env R) (env C) (env t) (env J) := by
  simp only [poolF,pool,sat,iffS,competingS,push]

def bankF (J t l θ w B : Nat) : F :=
  (both (indexedF B w) (.all (.all (iffF (valF (B+2) 1 0) (both (.mem 1 (w+2)) (runningF (J+2) (t+2) (l+2) (θ+2) 1 0))))))

theorem bankS (env : Nat → V) (J t l θ w B : Nat) :
    sat (bankF J t l θ w B) env ↔ bank (env J) (env t) (env l) (env θ) (env w) (env B) := by
  simp only [bankF,bank,andS,indexedS,sat,iffS,valS,runningS,push]

def stageRowF (w a θ A t C b e B n f : Nat) : F :=
  (ex (ex (ex (both (valF (B+3) (n+3) 2) (both (cofinalAtF (e+3) (t+3) (b+3) (n+3) 1) (both (.mem 1 (t+3)) (both (capListF (w+3) (θ+3) (a+3) 0) (both (addsF (C+3) 0 2 (b+3)) (entryF (w+3) (a+3) (θ+3) (A+3) 1 0 (f+3))))))))))

theorem stageRowS (env : Nat → V) (w a θ A t C b e B n f : Nat) :
    sat (stageRowF w a θ A t C b e B n f) env ↔ stageRow (env w) (env a) (env θ) (env A) (env t) (env C) (env b) (env e) (env B) (env n) (env f) := by
  simp only [stageRowF,stageRow,exS,andS,valS,cofinalAtS,sat,capListS,addsS,entryS,push]

def rowsF (w a θ A t C b e B W : Nat) : F :=
  (both (indexedF W w) (.all (.all (iffF (valF (W+2) 1 0) (both (.mem 1 (w+2)) (stageRowF (w+2) (a+2) (θ+2) (A+2) (t+2) (C+2) (b+2) (e+2) (B+2) 1 0))))))

theorem rowsS (env : Nat → V) (w a θ A t C b e B W : Nat) :
    sat (rowsF w a θ A t C b e B W) env ↔ rows (env w) (env a) (env θ) (env A) (env t) (env C) (env b) (env e) (env B) (env W) := by
  simp only [rowsF,rows,andS,indexedS,sat,iffS,valS,stageRowS,push]

def raisedF (J θ t h j : Nat) : F :=
  (.all (.all (iffF (valF (j+2) 1 0) (both (.mem 1 (θ+2)) (raiseF (J+2) (t+2) (h+2) 1 0)))))

theorem raisedS (env : Nat → V) (J θ t h j : Nat) :
    sat (raisedF J θ t h j) env ↔ raised (env J) (env θ) (env t) (env h) (env j) := by
  simp only [raisedF,raised,sat,iffS,valS,andS,raiseS,push]

def mergedF (W θ t b h j : Nat) : F :=
  (.all (.all (iffF (valF (j+2) 1 0) (both (.mem 1 (θ+2)) (combinedF (h+2) (W+2) (b+2) (t+2) 1 0)))))

theorem mergedS (env : Nat → V) (W θ t b h j : Nat) :
    sat (mergedF W θ t b h j) env ↔ merged (env W) (env θ) (env t) (env b) (env h) (env j) := by
  simp only [mergedF,merged,sat,iffS,valS,andS,combinedS,push]

def recipeF (w a θ R Q e l A t C j : Nat) : F :=
  (alt (both (voidF t) (.all (.imp (.mem 0 (θ+1)) (valF (j+1) 0 (t+1))))) (ex (ex (ex (both (.mem 2 (t+3)) (both (poolF (Q+3) (a+3) (θ+3) (R+3) (C+3) (t+3) 1) (both (entryF (w+3) (a+3) (θ+3) (A+3) 2 (C+3) 0) (alt (both (succF 2 (t+3)) (raisedF 1 (θ+3) (t+3) 0 (j+3))) (both (limF (t+3)) (both (lastBaseF (t+3) 2) (ex (ex (both (bankF 3 (t+5) (l+5) (θ+5) (w+5) 1) (both (rowsF (w+5) (a+5) (θ+5) (A+5) (t+5) (C+5) 4 (e+5) 1 0) (mergedF 0 (θ+5) (t+5) 4 2 (j+5))))))))))))))))

theorem recipeS (env : Nat → V) (w a θ R Q e l A t C j : Nat) :
    sat (recipeF w a θ R Q e l A t C j) env ↔ recipe (env w) (env a) (env θ) (env R) (env Q) (env e) (env l) (env A) (env t) (env C) (env j) := by
  simp only [recipeF,recipe,orS,andS,voidS,sat,valS,exS,poolS,entryS,succS,raisedS,limS,lastBaseS,bankS,rowsS,mergedS,push]

def criterionF (w a θ R Q e l A x : Nat) : F :=
  (ex (ex (ex (both (ruleF (x+3) 2 1 0) (recipeF (w+3) (a+3) (θ+3) (R+3) (Q+3) (e+3) (l+3) (A+3) 2 1 0)))))

theorem criterionS (env : Nat → V) (w a θ R Q e l A x : Nat) :
    sat (criterionF w a θ R Q e l A x) env ↔ criterion (env w) (env a) (env θ) (env R) (env Q) (env e) (env l) (env A) (env x) := by
  simp only [criterionF,criterion,exS,andS,ruleS,recipeS,push]

end IU4103
