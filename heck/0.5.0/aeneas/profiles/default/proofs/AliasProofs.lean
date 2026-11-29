import HeckAliases

namespace HeckVerification

/-- The release's blanket alias has exactly the result of its supplied snake
case method, including any modeled failure or divergence. -/
theorem to_snek_case_delegates {T : Type u} {Owned : Type v}
    (base : heck.snake.ToSnakeCase T Owned) (input : T) :
    heck.snake.ToSnekCase.Blanket.to_snek_case base input = base.to_snake_case input := rfl

/-- The release's blanket shouty alias directly delegates to its supplied
shouty snake case method. -/
theorem to_shouty_snek_case_delegates {T : Type u} {Owned : Type v}
    (base : heck.shouty_snake.ToShoutySnakeCase T Owned) (input : T) :
    heck.shouty_snake.ToShoutySnekCase.Blanket.TO_SHOUTY_SNEK_CASE base input =
      base.to_shouty_snake_case input := rfl

/-- The release's blanket Pascal alias directly delegates to its supplied
upper camel case method. -/
theorem to_pascal_case_delegates {T : Type u} {Owned : Type v}
    (base : heck.upper_camel.ToUpperCamelCase T Owned) (input : T) :
    heck.upper_camel.ToPascalCase.Blanket.to_pascal_case base input =
      base.to_upper_camel_case input := rfl

end HeckVerification
