import IU13BSafetyPolicy

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

def Tracks (M : ZFCModel.{0}) (H U V b e u v : M.obj) :=
  ∀ i, M.mem i M.omega →
    (M.mem i e ↔ M.mem (M.app b (M.succ i)) H) ∧
    (M.mem i u ↔ M.mem (M.app b (M.succ i)) U) ∧
    (M.mem i v ↔ M.mem (M.app b (M.succ i)) V)

/-- Every infinite legal play on the lifted tree projects into
the given payoff. No strategies occur in this property. -/
def Projects (M : ZFCModel.{0}) (D L R p H U V W A : M.obj) :=
  M.sub U H ∧ M.sub V H ∧
  ∀ x e u v b, real M x → real M e → real M u → real M v →
    Path M D L R p x b → Tracks M H U V b e u v → winII M M.omega W A x e u v

theorem play_mono (s : M.sub S T) (w : playBit M S i n x e u v) : playBit M T i n x e u v := by
  obtain ⟨a,b,c,d,j,k,l,r,y,h,z,p',q',m,t⟩ := w
  exact ⟨a,b,c,d,j,k,l,r,y,h,z,p',q',m,s _ t⟩

theorem legal_tapes (su : M.sub S T) (sv : M.sub J T) (hu : real M u) (hv : real M v)
    (a : againstII M T S J x e u v) : M.sub u e ∧ M.sub v e := by
  constructor
  · intro i hi
    obtain ⟨_,_,d,b,_⟩ := a i ((M.laws.power_spec _ _).mp hu _ hi)
    exact d.mpr (play_mono su (b.mp hi))
  intro i hi
  obtain ⟨_,_,d,_,b⟩ := a i ((M.laws.power_spec _ _).mp hv _ hi)
  exact d.mpr (play_mono sv (b.mp hi))

theorem winning_second (d : Projects M D L R p H U V W A) (y : Safe M D L R Y)
    (hp : M.mem p Y) : ∃ T S J, winsII M W A T S J := by
  obtain ⟨f,g,mf,mg,k⟩ := safe_choices y
  obtain ⟨T,t⟩ := table M Y p f g H
  obtain ⟨S,s⟩ := table M Y p f g U
  obtain ⟨J,j⟩ := table M Y p f g V
  have su := s.mono t d.1
  have sv := j.mono t d.2.1
  refine ⟨T,S,J,t.legal,su,sv,?_⟩
  intro x e u v hx he hu hv a
  obtain ⟨b,w⟩ := walk mf mg hp x
  obtain ⟨ue,ve⟩ := legal_tapes su sv hu hv a
  apply d.2.2 x e u v b hx he hu hv (w.path y.1 mf mg k)
  intro i hi
  obtain ⟨_,rfl,r,q,h⟩ := a i hi
  exact ⟨r.trans (t.read mf mg hp hi w ue ve),q.trans (s.read mf mg hp hi w ue ve),
    h.trans (j.read mf mg hp hi w ue ve)⟩

end IU13B.ModelBT.Wadge.Safety
