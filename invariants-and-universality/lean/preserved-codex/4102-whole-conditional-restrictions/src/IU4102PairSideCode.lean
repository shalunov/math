import IU4102PairRosters
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- A fixed flag selects one of two closed membership formulas. -/
noncomputable def flagF (p : Prop) : F := by
  classical
  exact if p then .imp .bot .bot else .bot

theorem flagS (s : Nat → V) (p : Prop) : sat (flagF p) s ↔ p := by
  by_cases h : p <;> simp [flagF,h,sat]

def labelInjF (f : Nat) : F :=
  .all (.all (.all (.imp (valF (f+3) 2 0) (.imp (valF (f+3) 1 0) (.eq 2 1)))))

theorem labelInjS (s : Nat → V) (f : Nat) : sat (labelInjF f) s ↔ inj (s f) := by
  simp only [labelInjF,inj,sat,valS,push]

def labelOntoF (w f : Nat) : F :=
  .all (.imp (.mem 0 (w+1)) (ex (valF (f+2) 0 1)))

theorem labelOntoS (s : Nat → V) (w f : Nat) :
    sat (labelOntoF w f) s ↔ onto (s f) (el (s w)) := by
  simp only [labelOntoF,onto,el,sat,exS,valS,push]

/-- The predicate for the target of the injection takes the target slot
in coordinate zero, followed by the original environment. -/
def slotEmbF (w : Nat) (p : F) : F :=
  ex <| both (rankFamF (w+1) 0) <| both (labelInjF 0) <|
    .all <| .all <| .imp (valF 2 1 0) <| reindex (fun | 0 => 0 | n+1 => n+3) p

theorem slotEmbS (s : Nat → V) (w : Nat) (p : F) :
    sat (slotEmbF w p) s ↔ emb (el (s w)) (fun l => sat p (push l s)) := by
  have read (f m l : V) :
      sat (reindex (fun | 0 => 0 | n+1 => n+3) p) (push l (push m (push f s))) ↔
        sat p (push l s) := by
    apply reindexSat
    intro n
    cases n <;> rfl
  simp only [slotEmbF,exS,andS,rankFamS,labelInjS,sat,valS,push,read]
  constructor
  · rintro ⟨f,gf,fi,ok⟩
    exact ⟨f,retype gf ok,fi⟩
  rintro ⟨f,gf,fi⟩
  exact ⟨f,retype gf (fun _ _ _ => trivial),fi,fun _ _ ml => (typed gf ml).2⟩

def labelParentF (w a L W i f : Nat) : F :=
  .all (.all (.imp (valF (f+2) 1 0) (siblingsF (w+2) (a+2) (L+2) (W+2) (i+2) 1 0)))

theorem labelParentS (s : Nat → V) (w a L W i f : Nat) :
    sat (labelParentF w a L W i f) s ↔
      ∀ k l, val (s f) k l → Siblings (s w) (s a) (s L) (s W) (s i) k l := by
  simp only [labelParentF,sat,valS,siblingsS,push]

def inFibreF (w a L W i k l : Nat) : F :=
  both (.mem l w) (siblingsF w a L W i k l)

theorem inFibreS (s : Nat → V) (w a L W i k l : Nat) :
    sat (inFibreF w a L W i k l) s ↔
      InFibre (s w) (s a) (s L) (s W) (s i) (s k) (s l) := by
  simp only [inFibreF,InFibre,andS,sat,siblingsS]

noncomputable def sharedLabelsF (w a L W i f : Nat) (priv : Prop) : F :=
  both (mapsF f w w) <| both (labelInjF f) <| both (labelParentF w a L W i f) <|
    both (.all (.imp (.mem 0 (w+1)) (slotEmbF (w+1)
      (both (inFibreF (w+2) (a+2) (L+2) (W+2) (i+2) 1 0) (ex (valF (f+3) 0 1)))))) <|
    both (.imp (flagF (¬ priv)) (labelOntoF w f)) <|
    .imp (flagF priv) <| .all <| .imp (.mem 0 (w+1)) <| slotEmbF (w+1) <|
      both (inFibreF (w+2) (a+2) (L+2) (W+2) (i+2) 1 0) (.imp (ex (valF (f+3) 0 1)) .bot)

theorem sharedLabelsS (s : Nat → V) (w a L W i f : Nat) (priv : Prop) :
    sat (sharedLabelsF w a L W i f priv) s ↔
      SharedLabels (s w) (s a) (s L) (s W) (s i) (s f) priv := by
  simp only [sharedLabelsF,andS,mapsS,labelInjS,labelParentS,sat,slotEmbS,inFibreS,
    exS,valS,flagS,labelOntoS,push]
  exact ⟨fun ⟨g,h,b,c,d,e⟩ => ⟨g,h,b,c,d,e⟩,
    fun h => ⟨h.labels,h.single,h.parent,h.common,h.limited,h.other⟩⟩

noncomputable def classLabelsF (w a L W i f : Nat) (multiple : Prop) : F :=
  both (mapsF f w w) <| both (labelOntoF w f) <| both (labelParentF w a L W i f) <|
    both (.imp (flagF (¬ multiple)) (labelInjF f)) <|
      .imp (flagF multiple) <| .all <| .imp (.mem 0 (w+1)) <| slotEmbF (w+1) (valF (f+2) 0 1)

theorem classLabelsS (s : Nat → V) (w a L W i f : Nat) (multiple : Prop) :
    sat (classLabelsF w a L W i f multiple) s ↔
      ClassLabels (s w) (s a) (s L) (s W) (s i) (s f) multiple := by
  simp only [classLabelsF,andS,mapsS,labelOntoS,labelParentS,sat,flagS,labelInjS,slotEmbS,valS,push]
  exact ⟨fun ⟨g,h,b,c,d⟩ => ⟨g,h,b,c,d⟩,fun h => ⟨h.labels,h.covers,h.parent,h.unique,h.many⟩⟩

noncomputable def pairSideF (w a L W k i j c p q e : Nat) (priv localOnly : Prop) : F :=
  both (sharedLabelsF w a L W k c priv) <| both (classLabelsF w a L W i p priv) <|
    both (sharedLabelsF w a L W i q localOnly) (classLabelsF w a L W j e (¬ priv ∧ localOnly))

theorem pairSideS (s : Nat → V) (w a L W k i j c p q e : Nat) (priv localOnly : Prop) :
    sat (pairSideF w a L W k i j c p q e priv localOnly) s ↔
      PairSide (s w) (s a) (s L) (s W) (s k) (s i) (s j) (s c) (s p) (s q) (s e) priv localOnly := by
  simp only [pairSideF,andS,sharedLabelsS,classLabelsS]
  exact ⟨fun ⟨r,t,u,v⟩ => ⟨r,t,u,v⟩,fun h => ⟨h.common,h.classes,h.sharedClasses,h.extra⟩⟩

#print axioms slotEmbS
#print axioms sharedLabelsS
#print axioms classLabelsS
#print axioms pairSideS
end IU4102.Native
