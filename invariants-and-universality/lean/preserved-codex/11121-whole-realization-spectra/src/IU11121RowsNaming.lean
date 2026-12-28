import IU11121RowsEnvelope
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Encloses (V : ZFCModel.{0}) (ω b g H a v : V.obj) :=
  ∃ w, V.mem w H ∧
    (∀ n, V.mem n ω → ∃ u e, V.atPair w n e ∧ V.atPair v n u ∧ V.sub a e ∧ CodedUnion V ω u e) ∧
    ∀ t, V.mem t b → (∀ n e, V.mem n ω → V.atPair w n e → V.sub t e) →
      ∀ z y, V.atPair g t z → V.atPair g a y → V.sub z y

def Tower (V : ZFCModel.{0}) (c t : V.obj) :=
  (∃ e, V.Map t V.omega e) ∧ ∀ n, V.mem n V.omega → ArrayOf V (V.app t n) c

theorem event_tower (P : Data V j x b c f g) (mh : V.Map h V.omega b) :
    ∃ t, Tower V c t ∧ ∀ n, V.mem n V.omega → ∃ w, OuterSequence V b g (V.app h n) w ∧
      ∀ m, V.mem m V.omega → UnionSeq V.toSets (V.app (V.app t n) m) (V.app w m) := by
  obtain ⟨H,hH⟩ := V.map_space V.omega b
  obtain ⟨U,hU⟩ := V.map_space V.omega c
  obtain ⟨A,hA⟩ := V.map_space V.omega U
  obtain ⟨_,mg⟩ := P.ext.1
  obtain ⟨r,hr⟩ := V.relate V.omega A (push V.omega (push b (push g (push H (V.env h)))))
    (fun s => ∃ a, V.atPair (s 6) (s 0) a ∧ Encloses V (s 2) (s 3) (s 4) (s 5) a (s 1)) (by
      unfold Encloses CodedUnion
      sets16410)
  obtain ⟨t,mt,ev⟩ := select hr (by
    intro n mn
    obtain ⟨w,seq,op⟩ := outer_sequence P (mh.2 _ mn).1
    obtain ⟨v,⟨⟨_,mv⟩,row⟩,un⟩ := gather_opens (V := V) seq.1 op
    refine ⟨v,(hA _).mpr ⟨mv.1,fun _ m => ⟨(hU _).mpr (row _ m),(mv.2 _ m).2⟩⟩,
      _,(mh.2 _ mn).2,w,(hH _).mpr seq.1,?_,?_⟩
    · exact fun i mi => ⟨_,_,(seq.1.2 _ mi).2,(mv.2 _ mi).2,seq.2.1 _ mi,
        (union_iff (V := V) (row _ mi)).mpr (un _ mi).2⟩
    intro e me sub z y ez ay
    have le := seq.2.2 e me (fun i mi => sub i _ mi (seq.1.2 _ mi).2)
    exact (map_at mg ez) ▸ (map_at mg ay) ▸ le)
  have rw' (n) (mn : V.mem n V.omega) := (hA _).mp (mt.2 _ mn).1
  have row (n m) (mn : V.mem n V.omega) (mm : V.mem m V.omega) :=
    (hU _).mp ((rw' _ mn).2 _ mm).1
  refine ⟨t,⟨⟨_,mt⟩,fun n mn => ⟨⟨_,rw' _ mn⟩,fun m mm => row n m mn mm⟩⟩,?_⟩
  intro n mn
  obtain ⟨a,ma,w,mw,all,bd⟩ := ev n mn
  have mw' := (hH _).mp mw
  change V.atPair h n a at ma
  rw [map_at mh ma]
  refine ⟨w,⟨mw',?_,?_⟩,?_⟩
  · intro i mi
    obtain ⟨_,_,e,_,sub,_⟩ := all i mi
    exact (map_at mw' e).symm ▸ sub
  · intro s ms sub
    apply bd s ms _ _ _ (mg.2 _ ms).2 (mg.2 _ (by rw [← map_at mh ma]; exact (mh.2 _ mn).1)).2
    exact fun i _ mi ew => (map_at mw' ew) ▸ sub i mi
  intro i mi
  obtain ⟨u,e,ew,eu,_,un⟩ := all i mi
  apply (union_iff (V := V) (row _ _ mn mi)).mp
  rw [map_at mw' ew,map_at (rw' _ mn) eu]
  exact un

theorem named_events (R : RandomOver V W k) (P : Data V R.bits R.space R.events c f R.ν)
    (mh : V.Map h V.omega R.events) :
    ∃ t, Tower V c t ∧ ∀ n, V.mem n V.omega →
      (W.mem (R.old (V.app h n)) R.G ↔ ∀ i, V.mem i V.omega → ∃ m, V.mem m V.omega ∧
        W.mem (R.old (V.app (V.app (V.app t n) i) m)) R.G) := by
  obtain ⟨t,mt,ev⟩ := event_tower P mh
  refine ⟨_,mt,?_⟩
  intro n mn
  obtain ⟨w,sw,un⟩ := ev _ mn
  rw [outer_sequence_truth R P (mh.2 _ mn).1 sw]
  exact forall_congr' fun i => forall_congr' fun mi =>
    let mv := (mt.2 _ mn).2 _ mi
    test_union R P ⟨mv.1,fun _ m => ⟨P.field (mv.2 _ m).1,(mv.2 _ m).2⟩⟩ (un i mi)

end
end IU11121.Spectra.FreshRows
