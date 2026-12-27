import RealizedGroups1796

/-! A family is one local graph name. Different representatives of the
same host package have the same incoming embeddings. Exact minima below
are for the package classes, compared by actual named topological maps. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {A D E : WTests.{u}} {J : Type u}
  {P : WTests.{u} → Prop}

theorem coherent : ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ A, Own M A → ∀ D, Own M D →
    ∀ E, Own M E → Same G (pack D) (pack E) → Into G D A → Into G E A := by
  have h (A D : WTests.{u}) (F : W.{u}) := valid A D F
  unfold Truth at h
  filter_upwards [diagonal fun A => diagonal fun D => diagonal (h A D)] with M v G A ha D hd E he e t
  obtain ⟨F,hf,m,i⟩ := t
  have b := G.meet e ((v _ ha _ hd _ hf G).mpr m)
  refine ⟨_,hf,(v _ ha _ he _ hf G).mp (G.mono ?_ b),fun x hx y hy z hz p q => ?_⟩
  · exact (value_iff A E F _).mpr (transport inf_le_left ((value_iff A D F _).mp inf_le_right))
  · have c := Same.symm (G.mono (pack_eq (D := D) (E := E) le_rfl).1 e)
    exact i x hx y hy z hz (G.mono (edge_move inf_le_left inf_le_right) (G.meet c p))
      (G.mono (edge_move inf_le_left inf_le_right) (G.meet c q))

def ByMap (G : Generic M C.{u}) (D A : WTests.{u}) : Prop :=
  ∃ (a : Local M A) (s : Base G a) (d : Local M D) (t : Base G d), Named s t

def Family (G : Generic M C.{u}) (P : WTests.{u} → Prop) (J : Type u) (L : W.{u}) : Prop :=
  Own M L ∧ IU1794.Extension.Reads G J L ∧
  (∀ j : J, Has M j → ∃ D, Own M D ∧ P D ∧ Interpreted G D ∧ Same G (Raw.read L j) (pack D)) ∧
  ∀ A, Own M A → P A → Interpreted G A ∧
    ∃ j : J, Has M j ∧ ∃ D, Own M D ∧ P D ∧ Same G (Raw.read L j) (pack D) ∧ ByMap G D A

def Minimum (G : Generic M C.{u}) (P : WTests.{u} → Prop) : Prop :=
  (∃ L, Family G P (Color (2 ^ K)) L) ∧
    ∀ j : Color (2 ^ K.{u}), Has M j → ∀ L, Own M L →
      (∃ A, Own M A ∧ P A ∧ Interpreted G A ∧
        ∀ i : j.toOrd.val.ToType, Has M i → ∀ D, Own M D → Same G (Raw.read L i) (pack D) →
          ¬ByMap G D A) ∧ ¬Family G P j.toOrd.val.ToType L

theorem minimum (h : GCH.{u}) (p : Calculated P) (hp : ∀ A, P A → Based A) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, Minimum G P := by
  filter_upwards [lists h p,coherent,interpreted] with M l c r G
  obtain ⟨⟨L,hl,rd,slots,cov⟩,lo⟩ := l G
  have repr (A) (ha : Own M A) (pa : P A) := r G A ha (hp A pa)
  constructor
  · refine ⟨L,hl,rd,?_,?_⟩
    · intro j hj
      obtain ⟨D,hd,pd,k⟩ := slots j hj
      exact ⟨D,hd,pd,repr D hd pd,k⟩
    · intro A ha pa
      obtain ⟨j,hj,E,he,e,m⟩ := cov A ha pa
      obtain ⟨D,hd,pd,f⟩ := slots j hj
      obtain ⟨a,s,_⟩ := repr A ha pa
      obtain ⟨d,t,_⟩ := repr D hd pd
      exact ⟨repr A ha pa,j,hj,D,hd,pd,f,a,s,d,t,
        read_into s t (c G A ha E he D hd (Same.trans (Same.symm e) f) m)⟩
  · intro j hj Q hq
    obtain ⟨A,ha,pa,g⟩ := (lo j hj Q hq).1
    have miss (i : j.toOrd.val.ToType) (hi : Has M i) (D) (hd : Own M D)
        (e : Same G (Raw.read Q i) (pack D)) : ¬ ByMap G D A := by
      rintro ⟨_,s,_,t,z⟩
      exact g i hi D hd e (into_read s t z)
    refine ⟨⟨A,ha,pa,repr A ha pa,miss⟩,fun f => ?_⟩
    obtain ⟨i,hi,D,hd,_,e,z⟩ := (f.2.2.2 A ha pa).2
    exact miss i hi D hd e z

end IU1796.Groups
