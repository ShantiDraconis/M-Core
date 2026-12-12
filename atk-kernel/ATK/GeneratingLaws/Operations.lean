import ATK.GeneratingLaws.Operators
namespace ATK.GeneratingLaws
theorem compose {P Q R : Prop} (f : P → Q) (g : Q → R) : P → R := fun p => g (f p)
end ATK.GeneratingLaws
