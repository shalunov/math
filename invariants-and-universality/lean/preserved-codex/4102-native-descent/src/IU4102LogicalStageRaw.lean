import IU4102LogicalLimitMessage
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def PhysicalMaskAt (w a L W i U D : V) : Prop :=
  (∃ l n b, AddressIndex a L i l n ∧ val W i b ∧ ChildMaskGraph w b U n D) ∨
    ((¬ ∃ l n, AddressIndex a L i l n) ∧ U = D)

def physicalMaskAtF (w a L W i U D : Nat) : F :=
  alt (ex <| ex <| ex <| both (addressIndexF (a+3) (L+3) (i+3) 2 1) <|
    both (valF (W+3) (i+3) 0) (childMaskGraphF (w+3) 0 (U+3) 1 (D+3)))
    (both (.imp (ex (ex (addressIndexF (a+2) (L+2) (i+2) 1 0))) .bot) (.eq U D))

theorem physicalMaskAtS (s : Nat → V) (w a L W i U D : Nat) :
    sat (physicalMaskAtF w a L W i U D) s ↔ PhysicalMaskAt
      (s w) (s a) (s L) (s W) (s i) (s U) (s D) := by
  simp only [physicalMaskAtF,PhysicalMaskAt,orS,andS,exS,addressIndexS,childMaskGraphS,valS,sat,push,Not]

theorem physicalMaskAtEntry {w a L W S i U D : V} {Dom : V → Prop}
    (gS : fam S Dom) (iU : val S i U) :
    PhysicalMaskAt w a L W i U D ↔ SuccessorMaskAt w a L W S i D := by
  constructor
  · rintro (⟨l,n,b,ni,ib,mm⟩|⟨none,e⟩)
    · exact .inl ⟨l,n,b,U,ni,ib,iU,mm⟩
    · exact .inr ⟨none,e ▸ iU⟩
  · rintro (⟨l,n,b,U',ni,ib,iu,mm⟩|⟨none,iD⟩)
    · exact .inl ⟨l,n,b,ni,ib,(unique gS iu iU) ▸ mm⟩
    · exact .inr ⟨none,unique gS iU iD⟩

theorem actualPhysicalMaskAt (H : ZF V) {w a L W i j U : V}
    (hw : omega w) (lad : ladder w a L) (space : SpacedLadders w a L)
    (bank : PhysicalWordBijections w a L W) (ia : i ∈ a) (sj : succ j i)
    (gU : graph U (el w) (fun S => sub S w)) :
    ∃ D, graph D (el w) (fun S => sub S w) ∧
      ∀ D', PhysicalMaskAt w a L W i U D' ↔ D' = D := by
  obtain ⟨Q,eQ⟩ := sep H a (fun r => ∃ k, succ k r) (ex (succF 0 1)) (fun _ => a)
    (by intros; simp only [exS,succS,push])
  obtain ⟨S,gS,eS⟩ := constantGraph (A := fun r => r ∈ a ∧ ∃ k, succ k r)
    (B := fun _ => True) H ⟨Q,eQ⟩ (c := U) trivial
  obtain ⟨D,eD⟩ := successorMaskAtTotal H hw lad space bank gS
    (fun r mask rm => ((eS r mask).mp rm).2.symm ▸ gU) ia ⟨j,sj⟩
  have iU := (eS i U).mpr ⟨⟨ia,j,sj⟩,rfl⟩
  have e (D' : V) := (physicalMaskAtEntry gS iU (D := D')).trans (eD D')
  have v : graph D (el w) (fun S => sub S w) := by
    rcases (e D).mpr rfl with ⟨_,_,_,_,_,m⟩|⟨_,eq⟩
    · exact m.1
    · exact eq ▸ gU
  exact ⟨D,v,e⟩

def LogicalStageRaw (w a L W E i j Slots prev D : V) : Prop :=
  ∃ K, LogicalMaskBank w E j Slots prev K ∧ PhysicalMaskAt w a L W i K D

def logicalStageRawF (w a L W E i j Slots prev D : Nat) : F :=
  ex (both (logicalMaskBankF (w+1) (E+1) (j+1) (Slots+1) (prev+1) 0)
    (physicalMaskAtF (w+1) (a+1) (L+1) (W+1) (i+1) 0 (D+1)))

theorem logicalStageRawS (s : Nat → V) (w a L W E i j Slots prev D : Nat) :
    sat (logicalStageRawF w a L W E i j Slots prev D) s ↔ LogicalStageRaw
      (s w) (s a) (s L) (s W) (s E) (s i) (s j) (s Slots) (s prev) (s D) := by
  simp only [logicalStageRawF,LogicalStageRaw,exS,andS,logicalMaskBankS,physicalMaskAtS,push]

/-- The normative logical row list and the live preceding physical
roster determine one exact new raw payload. It is the unaddressed
mask bank or its actual every-parent placement, as appropriate. -/
theorem actualLogicalStageRaw (H : ZF V) {w a L W C E i j Slots prev : V}
    (hw : omega w) (lad : ladder w a L) (space : SpacedLadders w a L)
    (word : PhysicalWordBijections w a L W) (ia : i ∈ a) (sj : succ j i)
    (gs : RankedRoster w C i Slots) :
    ∃ D, graph D (el w) (fun U => sub U w) ∧
      ∀ D', LogicalStageRaw w a L W E i j Slots prev D' ↔ D' = D := by
  obtain ⟨K,mK⟩ := actualLogicalMaskBank (E := E) (j := j) (prev := prev) H gs
  obtain ⟨D,gD,eD⟩ := actualPhysicalMaskAt H hw lad space word ia sj mK.1
  refine ⟨D,gD,fun T => ⟨?_,fun e => ⟨K,mK,(eD T).mpr e⟩⟩⟩
  rintro ⟨K',mK',m⟩
  have e := graphValUnique H mK'.1 mK.1 (fun k v => (mK'.2 k v).trans (mK.2 k v).symm)
  subst K'
  exact (eD T).mp m

end IU4102.Native
