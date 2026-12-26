import IU4103Running
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def trF (a : Nat) : F :=
  (.all (.imp (.mem 0 (a+1)) (subF 0 (a+1))))

theorem trS (s : Nat → V) (a : Nat) :
    sat (trF a) s ↔ tr (s a) := by
  simp only [trF,tr,sat,subS,push]

def ordF (a : Nat) : F :=
  (both (trF a) (.all (.imp (.mem 0 (a+1)) (trF 0))))

theorem ordS (s : Nat → V) (a : Nat) :
    sat (ordF a) s ↔ ord (s a) := by
  simp only [ordF,ord,andS,trS,sat,push]

def rowF (a i x : Nat) : F :=
  (ex (both (valF (a+1) (i+1) 0) (.mem (x+1) 0)))

theorem rowS (s : Nat → V) (a i x : Nat) :
    sat (rowF a i x) s ↔ row (s a) (s i) (s x) := by
  simp only [rowF,row,exS,andS,valS,sat,push]

def ruleF (p S T Z : Nat) : F :=
  (ex (both (pairF 0 (T+1) (Z+1)) (pairF (p+1) (S+1) 0)))

theorem ruleS (s : Nat → V) (p S T Z : Nat) :
    sat (ruleF p S T Z) s ↔ rule (s p) (s S) (s T) (s Z) := by
  simp only [ruleF,rule,exS,andS,pairS,push]

def supF (j S s : Nat) : F :=
  (.all (iffF (.mem 0 (s+1)) (ex (ex (both (.mem 1 (S+3)) (both (valF (j+3) 1 0) (.mem 2 0)))))))

theorem supS (s : Nat → V) (j S b : Nat) :
    sat (supF j S b) s ↔ sup (s j) (s S) (s b) := by
  simp only [supF,sup,sat,iffS,exS,andS,valS,push]

def segmentGraph (f d u v : V) := graph f (el d) (fun x => x ∈ v ∧ x ∉ u)
def segmentGraphF (f d u v : Nat) : F :=
  (both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (d+3)) (both (both (.mem 0 (v+3)) (.imp (.mem 0 (u+3)) (.bot))) (pairF 2 1 0))))))) (.all (.imp (.mem 0 (d+1)) (ex (.all (iffF (valF (f+3) 2 0) (.eq 0 1)))))))

theorem segmentGraphS (s : Nat → V) (f d u v : Nat) :
    sat (segmentGraphF f d u v) s ↔ segmentGraph (s f) (s d) (s u) (s v) := by
  simp only [segmentGraphF,segmentGraph,graph,el,Not,andS,sat,exS,pairS,iffS,valS,push]

def tailF (u v d : Nat) : F :=
  (both (ordF d) (ex (both (segmentGraphF 0 (d+1) (u+1) (v+1)) (both (.all (.imp (.mem 0 (v+2)) (.imp (.imp (.mem 0 (u+2)) (.bot)) (ex (valF 2 0 1))))) (.all (.all (.all (.all (.imp (valF 4 3 1) (.imp (valF 4 2 0) (iffF (.mem 3 2) (.mem 1 0))))))))))))

theorem tailS (s : Nat → V) (u v d : Nat) :
    sat (tailF u v d) s ↔ tail (s u) (s v) (s d) := by
  simp only [tailF,tail,segmentGraph,Not,andS,ordS,exS,segmentGraphS,sat,valS,iffS,push]

def carrierGraph (f Q d Z : V) := graph f (row Q d) (el Z)
def carrierGraphF (f Q d Z : Nat) : F :=
  (both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (rowF (Q+3) (d+3) 1) (both (.mem 0 (Z+3)) (pairF 2 1 0))))))) (.all (.imp (rowF (Q+1) (d+1) 0) (ex (.all (iffF (valF (f+3) 2 0) (.eq 0 1)))))))

theorem carrierGraphS (s : Nat → V) (f Q d Z : Nat) :
    sat (carrierGraphF f Q d Z) s ↔ carrierGraph (s f) (s Q) (s d) (s Z) := by
  simp only [carrierGraphF,carrierGraph,graph,el,andS,sat,exS,rowS,pairS,iffS,valS,push]

def allows (Q d Z : V) := emb (row Q d) (el Z)
def allowsF (Q d Z : Nat) : F :=
  (ex (both (carrierGraphF 0 (Q+1) (d+1) (Z+1)) (.all (.all (.all (.imp (valF 3 2 0) (.imp (valF 3 1 0) (.eq 2 1))))))))

theorem allowsS (s : Nat → V) (Q d Z : Nat) :
    sat (allowsF Q d Z) s ↔ allows (s Q) (s d) (s Z) := by
  simp only [allowsF,allows,emb,carrierGraph,exS,andS,carrierGraphS,sat,valS,push]

def vector (f θ a : V) := graph f (el θ) (fun x => le x a)
def vectorF (f θ a : Nat) : F :=
  (both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (θ+3)) (both (alt (.mem 0 (a+3)) (.eq 0 (a+3))) (pairF 2 1 0))))))) (.all (.imp (.mem 0 (θ+1)) (ex (.all (iffF (valF (f+3) 2 0) (.eq 0 1)))))))

theorem vectorS (s : Nat → V) (f θ a : Nat) :
    sat (vectorF f θ a) s ↔ vector (s f) (s θ) (s a) := by
  simp only [vectorF,vector,graph,el,le,andS,sat,exS,orS,pairS,iffS,valS,push]

def admF (Q a θ R j : Nat) : F :=
  (both (vectorF j θ a) (.all (.all (.all (.all (.imp (.mem 3 (R+4)) (.imp (ruleF 3 2 1 0) (ex (ex (ex (both (supF (j+7) 5 2) (both (supF (j+7) 4 1) (both (tailF 2 1 0) (allowsF (Q+7) 0 3))))))))))))))

theorem admS (s : Nat → V) (Q a θ R j : Nat) :
    sat (admF Q a θ R j) s ↔ adm (s Q) (s a) (s θ) (s R) (s j) := by
  simp only [admF,adm,eachRule,vector,allows,andS,vectorS,sat,ruleS,exS,supS,tailS,allowsS,push]

end IU4103
