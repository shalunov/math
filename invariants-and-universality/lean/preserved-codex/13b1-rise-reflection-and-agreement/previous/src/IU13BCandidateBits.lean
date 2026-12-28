import IU13BCandidateEvent

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

/-! One Cantor real carries a family of binary relations. Tags will
separate membership, the natural-number diagram and the argument bits. -/
def Slot (M : ZFCModel.{0}) (h t i j z : M.obj) :=
  ∃ p q l, p = M.ordered i j ∧ M.atPair h p q ∧ l = M.ordered t q ∧ M.atPair h l z

def Bit (M : ZFCModel.{0}) (h t r i j : M.obj) :=
  ∃ z, Slot M h t i j z ∧ M.mem z r

theorem dBit (M : ZFCModel.{0}) (h t r i j : Nat) :
    M.D (fun s => Bit M (s h) (s t) (s r) (s i) (s j)) := by
  unfold Bit Slot
  int16410

theorem slot_total (p : Pairing M h) (ht : M.mem t M.omega) (hi : M.mem i M.omega)
    (hj : M.mem j M.omega) : ∃ z, M.mem z M.omega ∧ Slot M h t i j z := by
  obtain ⟨_,q,m,_⟩ := p
  have r := m.2 _ ((q _).mpr ⟨_,_,hi,hj,rfl⟩)
  have u := m.2 _ ((q _).mpr ⟨_,_,ht,r.1,rfl⟩)
  exact ⟨_,u.1,_,_,_,rfl,r.2,rfl,u.2⟩

theorem slot_inj {a b c} (p : Pairing M h) (u : Slot M h t i j z)
    (v : Slot M h a b c z) : t = a ∧ i = b ∧ j = c := by
  obtain ⟨_,_,m,l⟩ := p
  obtain ⟨_,q,_,rfl,f,rfl,g⟩ := u
  obtain ⟨_,s,_,rfl,k,rfl,e⟩ := v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M)
    (l _ _ (pair_domain m g).1 (pair_domain m e).1 ((map_at m g).trans (map_at m e).symm))
  exact ⟨rfl,ordered_inj (M := M)
    (l _ _ (pair_domain m f).1 (pair_domain m k).1 ((map_at m f).trans (map_at m k).symm))⟩

theorem read (p : Pairing M h) (u : Slot M h t i j z) : Bit M h t r i j ↔ M.mem z r := by
  refine ⟨?_,fun a => ⟨_,u,a⟩⟩
  rintro ⟨w,⟨_,q,_,rfl,f,rfl,g⟩,v⟩
  obtain ⟨_,s,_,rfl,k,rfl,e⟩ := u
  obtain ⟨_,_,m,_⟩ := p
  obtain rfl := (map_at m f).symm.trans (map_at m k)
  exact (map_at m g).symm.trans (map_at m e) ▸ v

theorem digit (top : ∀ P, M.mem P T ↔ CantorOpen M P) (c : Generated M (M.power M.omega) T C)
    (p : Pairing M h) (ht : M.mem t M.omega) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    Event M C (fun r => Bit M h t r i j) := by
  obtain ⟨z,hz,s⟩ := slot_total p ht hi hj
  obtain ⟨D,d⟩ := M.cut (M.power M.omega) (M.env z)
    (fun a => M.mem (a 1) (a 0)) (by int16410)
  change ∀ r, M.mem r D ↔ real M r ∧ M.mem z r at d
  refine ⟨D,c.opens _ ((top _).mpr ⟨fun _ m => ((d _).mp m).1,?_⟩),
    fun r hr => (d _).trans ((and_iff_right hr).trans (read p s).symm)⟩
  intro r m
  refine ⟨_,M.laws.infinity.1.2 _ hz,fun y hy w => (d _).mpr ⟨hy,?_⟩⟩
  exact (w _ ((M.mem_succ z z).mpr (.inr rfl))).mp ((d _).mp m).2

theorem decode (M : ZFCModel.{0}) (h t r : M.obj) :
    ∃ R, M.Rel M.omega M.omega R (Bit M h t r) :=
  M.relate M.omega M.omega (push h (push t (M.env r)))
    (fun s => Bit M (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply dBit)

end IU13B.ModelBT.Wadge.Projective.Candidate
