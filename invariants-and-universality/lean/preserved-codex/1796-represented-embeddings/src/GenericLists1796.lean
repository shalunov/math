import GroupNames1796

/-! Covering a class of packages on the generic quotient. A candidate list
is one arbitrary name, with no assumed ground list of its values. At each
slot and each possible Boolean value of equality, choose one representative.
This only multiplies the number of slots by the size of the algebra. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost FixedCardinal.SectionHost.Ascent
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {J : Type u} {P : WTests.{u} → Prop}

def Avoids (G : Generic M C.{u}) (A : WTests.{u}) (J : Type u) (L : W.{u}) : Prop :=
  ∀ j : J, Has M j → ∀ D : WTests.{u}, Own M D → Same G (Raw.read L j) (pack D) →
    ¬Into G D A

theorem avoid_name (h : GCH.{u}) (p : Calculated P) (hj : #J < 2 ^ K) (L : W.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∃ A, Own M A ∧ P A ∧ Avoids G A J L := by
  let I := {a : J × C.{u} // ∃ D, beq (Raw.read L a.1) (pack D) = a.2}
  choose H e using fun i : I => i.property
  have size : #I < 2 ^ K := by
    apply (mk_subtype_le _).trans_lt
    rw [mk_prod,lift_id,lift_id,(fixed_cohen h).size]
    exact mul_lt_of_lt (fixedK_uncountable.le.trans (cantor _).le) hj (cantor _)
  obtain ⟨A,pa,miss⟩ := p.2.2 I size H
  have bad (j : J) (D : WTests.{u}) (F : W.{u}) :
      beq (Raw.read L j) (pack D) ⊓ valueOf A D F = ⊥ := by
    let i : I := ⟨(j,beq (Raw.read L j) (pack D)),D,rfl⟩
    have he : beq (Raw.read L j) (pack (H i)) = beq (Raw.read L j) (pack D) := e i
    apply miss i _ F
    apply transport _ ((value_iff A D F _).mp inf_le_right)
    exact comp (Ascent.flip inf_le_left) (inf_le_left.trans_eq he.symm)
  have block (j : J) (D : WTests.{u}) (F : W.{u}) :=
    ((Truth.atom (beq (Raw.read L j) (pack D))).and (valid A D F)).no (bad j D F)
  filter_upwards [own A,diagonalS fun j => diagonal fun D => diagonal (block j D)]
    with M ha hm G
  refine ⟨A,ha,pa,fun j hj D hd e => ?_⟩
  rintro ⟨F,hf,t,_⟩
  exact hm j hj D hd F hf G ⟨e,t⟩

def CoversAt (G : Generic M C.{u}) (P : WTests.{u} → Prop) (J : Type u) (L : W.{u}) : Prop :=
  Own M L ∧ IU1794.Extension.Reads G J L ∧
  (∀ j : J, Has M j → ∃ D, Own M D ∧ P D ∧ Same G (Raw.read L j) (pack D)) ∧
  ∀ A, Own M A → P A → ∃ j : J, Has M j ∧ ∃ D, Own M D ∧
    Same G (Raw.read L j) (pack D) ∧ Into G D A

theorem attains (p : Calculated P) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∃ L, CoversAt G P (Color (2 ^ K)) L := by
  obtain ⟨I,H,sz,good,cov⟩ := p.1.1
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType (2 ^ K)).trans sz.symm)
  let R (j : Color (2 ^ K.{u})) := H (e j)
  let L := graph (fun j => pack (R j))
  have c (A : WTests.{u}) : ∀ᶠ M in club, P A → ∀ G : Generic M C.{u},
      ∃ j, Has M j ∧ Into G (R j) A := by
    by_cases ha : P A
    · obtain ⟨i,g⟩ := cov A ha
      obtain ⟨j,rfl⟩ := e.surjective i
      filter_upwards [has j,covered _ _ g] with M hj h _ G
      exact ⟨j,hj,h G⟩
    · exact Eventually.of_forall fun _ h => (ha h).elim
  have read := (truth_reads (Color (2 ^ K.{u})) L).yes
    (Raw.family_graph (fun j => pack (R j))).1
  filter_upwards [own L,read,diagonal c,diagonalS fun j => own (R j)] with M hl r b o G
  have result (j : Color (2 ^ K.{u})) : Same G (Raw.read L j) (pack (R j)) :=
    G.mono (graph_read (fun j => pack (R j)) j).ge G.top
  refine ⟨L,hl,r G,fun j hj => ⟨_,o j hj,good _,result j⟩,fun A ha pa => ?_⟩
  obtain ⟨j,hj,g⟩ := b A ha pa G
  exact ⟨j,hj,_,o j hj,result j,g⟩

def ExactAt (G : Generic M C.{u}) (P : WTests.{u} → Prop) : Prop :=
  (∃ L, CoversAt G P (Color (2 ^ K)) L) ∧
  ∀ j : Color (2 ^ K.{u}), Has M j → ∀ L : W.{u}, Own M L →
    (∃ A, Own M A ∧ P A ∧ Avoids G A j.toOrd.val.ToType L) ∧
    ¬CoversAt G P j.toOrd.val.ToType L

theorem lists (h : GCH.{u}) (p : Calculated P) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ExactAt G P := by
  have lo (j : Color (2 ^ K.{u})) : #j.toOrd.val.ToType < 2 ^ K := by
    rw [mk_toType]
    exact Cardinal.lt_ord.mp j.toOrd.property
  filter_upwards [attains p,diagonalS fun j => diagonal (avoid_name h p (lo j))]
    with M u l G
  refine ⟨u G,fun j hj L hl => ?_⟩
  obtain ⟨A,ha,pa,miss⟩ := l j hj L hl G
  refine ⟨⟨A,ha,pa,miss⟩,fun cov => ?_⟩
  obtain ⟨i,hi,D,hd,e,m⟩ := cov.2.2.2 A ha pa
  exact miss i hi D hd e m

end IU1796.Groups
